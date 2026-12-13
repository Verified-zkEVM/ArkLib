/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Projection
public import ArkLib.Interactive.Oracle.ToPlain

/-!
# Erasing the oracles of a choreography (`Choreo.erase`)

An oracle-mode choreography describes an interactive oracle reduction: the verifier queries the
input oracles and the prover's oracle messages instead of reading them. Its *erasure* is the plain
choreography of the same protocol in which the verifier reads every oracle in full. This module
defines the erasure `Choreo.erase` and proves that it commutes with the projections: erasing the
script and then projecting gives the same verifier and prover as projecting and then applying
`OracleVerifier.toPlain` and `OracleProtocolSpec.classicalProverToPlain`.

The erasure matters because ArkLib states soundness of oracle reductions through their plain
counterparts (`OracleVerifier.toPlain`, see `ArkLib.Interactive.Security.Agreement`). The
commutation theorems say that the plain reduction of an oracle choreography is again a
choreography, `Choreo.erase s`, so results proved for plain choreographies apply to it.

`Choreo.erase s` takes the input statement together with the input oracle data, and outputs the
output statement together with the output oracle data. It threads the concrete data
`d : c.bundle.Data` of the oracle scope through the script. An oracle message `x` joins `d`, and
the step `sendOracle X I` becomes `send X` on the plain protocol `p.toPlain`; this holds
by definition, with no casts. Each verifier computation runs on `d` (`VerifierComp.eval`), and its
checks become `check` steps (`Choreo.emitChecks`).

## Main definitions

* `Choreo.emitChecks`: prepend a list of already evaluated checks to a plain script as `check`
  steps.
* `Choreo.eraseAux`: the erasure of an oracle-mode script at oracle scope `c`, given the concrete
  data of `c`.
* `Choreo.erase`: the erasure of a top-level oracle-mode script, as a plain script over input
  statement and input oracle data.

## Main statements

* `Choreo.eraseAux_check`: the erasure of a check is the same check.
* `Choreo.eval_eraseAux`: the erasure makes the same checks and has the same output as the
  script.
* `Choreo.toPlain_oracleVerifier_eq_verifier_erase`:
  `(Choreo.oracleVerifier s).toPlain = Choreo.verifier (Choreo.erase s)`.
* `Choreo.prover_erase`: `Choreo.prover (Choreo.erase s) (stmt, inData) wit` is
  `p.classicalProverToPlain (Choreo.oracleProver s stmt inData wit)`.

## Implementation notes

`eraseAux` is defined by structural recursion on scripts of every mode, with the codomain family
`EraseAuxType` that is `PUnit` at `.plain`; see the implementation notes of
`ArkLib.Interactive.Choreo.Public` for why.
-/
@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

namespace Choreo

/-! ### Oracle erasure -/

/-- Prepend a list of already evaluated checks to a plain script as `check` steps, in order. -/
def emitChecks {P Q α : Type} {p : ProtocolSpec} :
    List VerifierCheck → PlainChoreo P Q α p → PlainChoreo P Q α p
  | [], k => k
  | chk :: cs, k => .check chk.name chk.holds (emitChecks cs k)

/-- The checks of `emitChecks cs k` are `cs` followed by the checks of `k`; the output is that of
`k`. -/
@[simp] theorem eval_emitChecks {P Q α : Type} {p : ProtocolSpec}
    (cs : List VerifierCheck) (k : PlainChoreo P Q α p) (tr : Transcript p) :
    (emitChecks cs k).eval () tr =
      let ev := k.eval () tr
      (cs ++ ev.1, ev.2.1, ev.2.2) := by
  induction cs with
  | nil => rfl
  | cons _ _ ih =>
      simp only [emitChecks, eval_check, ih, List.cons_append]

private theorem toProverStrategy_emitChecks {P Q α : Type} {p : ProtocolSpec} :
    (cs : List VerifierCheck) → (k : PlainChoreo P Q α p) → (q : P) →
    (emitChecks cs k).toProverStrategy q () = k.toProverStrategy q ()
  | [], _, _ => rfl
  | _ :: cs, k, q => toProverStrategy_emitChecks cs k q

/-- The type of `eraseAux` at mode `m`: `PUnit` for plain scripts, which have no oracles to
erase, and a function from the scope's oracle data to a plain script for oracle scripts. -/
def EraseAuxType (c : OracleScope) (Out : OracleBundle) (P Q StmtOut : Type) :
    (m : Mode) → m.Tree → Type 1
  | .plain, _ => PUnit.{2}
  | .oracle, p => c.bundle.Data → PlainChoreo P Q (StmtOut × Out.Data)
    (OracleProtocolSpec.toPlain p)

/-- **Oracle erasure at scope `c`.** Given the concrete data `d` of the oracle scope `c`,
`s.eraseAux d` is the plain script on `p.toPlain` in which each oracle message is a plain message
that joins `d`, each verifier computation runs on `d` and its checks become `check` steps, and the
output is the output statement paired with the output oracle data. The prover's steps are kept
unchanged. -/
def eraseAux {Out : OracleBundle} {P Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → EraseAuxType c Out P Q StmtOut m p
  | .plain, _, _, _ => PUnit.unit
  | .oracle, _, _, .finish outputOracles decision => fun d =>
      let (cs, out) := decision.eval d
      emitChecks cs (plainDone (out, outputOracles.f d))
  | .oracle, _, _, .send X msg k => fun d =>
      .send X (fun pState _ => msg pState d) fun x => eraseAux (k x) d
  | .oracle, c, _, .sendOracle X I msg k => fun d =>
      .send X (fun pState _ => (fun (x, p') => ⟨x, p'⟩) <$> msg pState d) fun x =>
        eraseAux (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x)
  | .oracle, _, _, .challenge C k => fun d =>
      .challenge C fun ch => eraseAux (k ch) d
  | .oracle, _, _, .proverUpdate step k => fun d =>
      .proverUpdate (fun pState _ => step pState d) (eraseAux k d)
  | .oracle, _, _, .verifierRun prog k => fun d =>
      let (cs, a) := prog.eval d
      emitChecks cs (eraseAux (k a) d)

/-- The erasure of a check is the same check, followed by the erasure of the rest. -/
@[simp]
theorem eraseAux_check {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
    {p : OracleProtocolSpec} (name : String) (ok : Bool) (k : Choreo .oracle c Out P Q StmtOut p)
    (d : c.bundle.Data) :
    (check name ok k).eraseAux d = check name ok (k.eraseAux d) :=
  rfl

/-- **Oracle erasure.** The plain choreography of the plain reduction of `s`: its input statement
is the input statement of `s` paired with the input oracle data, and its output statement is the
output statement of `s` paired with the output oracle data. See `eraseAux`. -/
def erase {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) :
    (StmtIn × In.Data) → PlainChoreo P Q (StmtOut × Out.Data) p.toPlain :=
  fun (stmt, inData) => (s stmt).eraseAux inData

/-! ### Commutation with `toPlain` and `classicalProverToPlain` -/

private def EvalEraseAuxProp (Out : OracleBundle) (P Q StmtOut : Type) :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → Prop
  | .plain, _, _, _ => True
  | .oracle, c, p, s =>
      ∀ (d : c.bundle.Data) (tr : OracleTranscript p),
        (s.eraseAux d).eval () (OracleProtocolSpec.toPlainTranscript p tr) =
          ((s.eval d tr).1, (s.eval d tr).2, ())

private theorem eval_eraseAux_aux {Out : OracleBundle} {P Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    (s : Choreo m c Out P Q StmtOut p) →
    EvalEraseAuxProp Out P Q StmtOut s
  | .plain, _, _, _ => trivial
  | .oracle, _, _, .finish _ _ => fun _ ⟨⟩ => by
      dsimp only [eraseAux, OracleProtocolSpec.toPlain, OracleProtocolSpec.toPlainTranscript]
      rw [eval_emitChecks]
      simp only [eval, VerifierComp.eval_pure, List.append_nil]
  | .oracle, _, _, .send _ _ k => fun d ⟨x, tr⟩ => eval_eraseAux_aux (k x) d tr
  | .oracle, c, _, .sendOracle X I _ k => fun d ⟨x, tr⟩ =>
      eval_eraseAux_aux (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x) tr
  | .oracle, _, _, .challenge _ k => fun d ⟨ch, tr⟩ => eval_eraseAux_aux (k ch) d tr
  | .oracle, _, _, .proverUpdate _ k => fun d tr => eval_eraseAux_aux k d tr
  | .oracle, _, _, .verifierRun prog k => fun d tr => by
      have ih := eval_eraseAux_aux (k (prog.eval d).2) d tr
      dsimp only [eraseAux] at ih ⊢
      rw [eval_emitChecks, ih]
      rfl

/-- The erasure makes the same checks as the script and outputs the script's output statement
paired with its output oracle data: `eval` of `s.eraseAux d` on the plain transcript
`p.toPlainTranscript tr` is `s.eval d tr`. -/
theorem eval_eraseAux {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
    {p : OracleProtocolSpec}
    (s : Choreo .oracle c Out P Q StmtOut p) (d : c.bundle.Data)
    (tr : OracleTranscript p) :
    (s.eraseAux d).eval () (p.toPlainTranscript tr) =
      ((s.eval d tr).1, (s.eval d tr).2, ()) :=
  eval_eraseAux_aux s d tr

/-- **Erasure commutes with the verifier projection.** The plain verifier of the oracle verifier
of `s` is the verifier of the erasure of `s`. -/
theorem toPlain_oracleVerifier_eq_verifier_erase
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) :
    (oracleVerifier s).toPlain = verifier (erase s) := by
  refine congrArg Verifier.mk ?_
  funext ⟨stmt, inData⟩ tr
  apply congrArg OptionT.mk
  apply congrArg pure
  change (oracleVerifier s).decisionOn (stmt, inData) (p.ofPlainTranscript tr) =
    if (((s stmt).eraseAux inData).toPublic.eval () tr).1.all VerifierCheck.holds then
      some (((s stmt).eraseAux inData).toPublic.eval () tr).2.1
    else none
  rw [eval_toPublic, oracleVerifier_decisionOn_eq]
  have hev := eval_eraseAux (s stmt) inData (p.ofPlainTranscript tr)
  rw [OracleProtocolSpec.toPlainTranscript_ofPlainTranscript] at hev
  rw [hev]

private def stripUnit {α Q : Type} : (α × Unit) × Q → α × Q :=
  fun x => (x.1.1, x.2)

private theorem mapOutput_joinSlot {ι : Type} {spec : OracleSpec ι}
    {P : PFunctor.{1, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {A B : Generic.Transcript roles p → Type}
    (f : ∀ tr, A tr → B tr)
    (comp : OracleComp spec (Generic.ProverStrategy roles spec p A)) :
    Strategy.mapOutput f (Strategy.joinSlot comp) =
      Strategy.joinSlot (Strategy.mapOutput f <$> comp) := by
  cases p with
  | pure _ =>
      simp only [Strategy.mapOutput, PureEnd.mapOutput, Strategy.joinSlot, _root_.map_bind,
        bind_map_left, id_eq]
  | liftBind _ _ =>
      simp only [Strategy.mapOutput, PureEnd.mapOutput, Strategy.joinSlot, _root_.map_bind,
        bind_map_left, id_eq]

private theorem focalToPlain_joinSlot {ι : Type} {spec : OracleSpec ι}
    {p : OracleProtocolSpec} {Out : OracleTranscript p → Type}
    (comp : OracleComp spec (OracleProverStrategy spec p Out)) :
    p.focalToPlain (Strategy.joinSlot comp) =
      Strategy.joinSlot (p.focalToPlain <$> comp) := by
  cases p with
  | pure _ =>
      dsimp only [OracleProtocolSpec.focalToPlain, OracleProtocolSpec.toPlain, Strategy.joinSlot]
      rw [bind_map_left]
  | liftBind a next =>
      cases a with
      | message _ =>
          dsimp only [OracleProtocolSpec.focalToPlain, OracleProtocolSpec.toPlain,
            Strategy.joinSlot]
          rw [bind_map_left]
          exact _root_.map_bind _ _ _
      | challenge _ =>
          dsimp only [OracleProtocolSpec.focalToPlain, OracleProtocolSpec.toPlain,
            Strategy.joinSlot]
          rw [bind_map_left]
          exact _root_.map_bind _ _ _
      | oracle _ _ =>
          dsimp only [OracleProtocolSpec.focalToPlain, OracleProtocolSpec.toPlain,
            Strategy.joinSlot]
          rw [bind_map_left]
          exact _root_.map_bind _ _ _

private def ToProverStrategyEraseAuxProp (Out : OracleBundle) (P Q StmtOut : Type) :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → Prop
  | .plain, _, _, _ => True
  | .oracle, c, p, s =>
      ∀ (d : c.bundle.Data) (pState : P),
        Strategy.mapOutput (fun _ => stripUnit) ((s.eraseAux d).toProverStrategy pState ()) =
          OracleProtocolSpec.focalToPlain p (s.toProverStrategy pState d)

private theorem toProverStrategy_eraseAux_aux {Out : OracleBundle} {Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {P : Type} → {p : m.Tree} →
    (s : Choreo m c Out P Q StmtOut p) →
    ToProverStrategyEraseAuxProp Out P Q StmtOut s
  | .plain, _, _, _, _ => trivial
  | .oracle, _, _, _, .finish outputOracles decision => fun d q => by
      dsimp only [eraseAux, OracleProtocolSpec.toPlain, OracleProtocolSpec.focalToPlain]
      rw [toProverStrategy_emitChecks]
      simp only [toProverStrategy, Strategy.mapOutput, PureEnd.mapOutput,
        LawfulApplicative.map_pure, stripUnit]
      rfl
  | .oracle, _, _, _, .send _ msg k => fun d pState => by
      have ih := fun x p' => toProverStrategy_eraseAux_aux (k x) d p'
      dsimp only [eraseAux, OracleProtocolSpec.toPlain,
        OracleProtocolSpec.focalToPlain] at ih ⊢
      simp only [toProverStrategy, Strategy.mapOutput, PureEnd.mapOutput,
        Choice.map, owner, plainRoles, _root_.map_bind, LawfulApplicative.map_pure]
      refine bind_congr fun ⟨x, p'⟩ => ?_
      exact congrArg pure (congrArg (Sigma.mk x) (ih x p'))
  | .oracle, c, _, _, .sendOracle X I msg k => fun d pState => by
      have ih := fun x p' =>
        toProverStrategy_eraseAux_aux (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x) p'
      dsimp only [eraseAux, OracleProtocolSpec.toPlain,
        OracleProtocolSpec.focalToPlain] at ih ⊢
      simp only [toProverStrategy, Strategy.mapOutput, PureEnd.mapOutput,
        Choice.map, owner, plainRoles, _root_.map_bind, bind_map_left, LawfulApplicative.map_pure]
      refine bind_congr fun (x, p') => ?_
      exact congrArg pure (congrArg (Sigma.mk x) (ih x p'))
  | .oracle, _, _, _, .challenge _ k => fun d pState => by
      have ih := fun ch => toProverStrategy_eraseAux_aux (k ch) d pState
      dsimp only [eraseAux, OracleProtocolSpec.toPlain,
        OracleProtocolSpec.focalToPlain] at ih ⊢
      simp only [toProverStrategy, Strategy.mapOutput, PureEnd.mapOutput,
        Choice.map, owner, plainRoles, LawfulApplicative.map_pure]
      exact congrArg pure (funext fun ch => ih ch)
  | .oracle, _, _, _, .proverUpdate step k => fun d pState => by
      have ih := fun p' => toProverStrategy_eraseAux_aux k d p'
      dsimp only [eraseAux] at ih ⊢
      simp only [toProverStrategy, mapOutput_joinSlot, focalToPlain_joinSlot, _root_.map_bind,
        LawfulApplicative.map_pure]
      congr 1
      refine bind_congr fun p' => ?_
      exact congrArg pure (ih p')
  | .oracle, _, _, _, .verifierRun prog k => fun d pState => by
      have ih := toProverStrategy_eraseAux_aux (k (prog.eval d).2) d pState
      dsimp only [eraseAux] at ih ⊢
      rw [toProverStrategy_emitChecks]
      exact ih

private theorem toProverStrategy_eraseAux
    {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : Choreo .oracle c Out P Q StmtOut p) (d : c.bundle.Data) (pState : P) :
    Strategy.mapOutput (fun _ => stripUnit) ((s.eraseAux d).toProverStrategy pState ()) =
      p.focalToPlain (s.toProverStrategy pState d) :=
  toProverStrategy_eraseAux_aux s d pState

/-- **Erasure commutes with the prover projection.** The honest prover of the erasure of `s` is
the plain prover (`OracleProtocolSpec.classicalProverToPlain`) of the honest oracle prover of `s`.
-/
theorem prover_erase
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (wit : P) :
    prover (erase s) (stmt, inData) wit =
      p.classicalProverToPlain (oracleProver s stmt inData wit) := by
  unfold prover erase oracleProver OracleProtocolSpec.classicalProverToPlain
  dsimp only
  change Strategy.mapOutput (fun _ => stripUnit) _ = _
  rw [← Generic.ProverStrategy.simulate_mapOutput, ← OracleProtocolSpec.simulate_focalToPlain,
    toProverStrategy_eraseAux]

end Choreo

end Interactive
