/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Projection
public import ArkLib.Interactive.Oracle.ToPlain

/-!
# Oracle erasure for `Choreo` (`Choreo.erase`)

This module defines `Choreo.erase`, which turns an oracle-mode choreography
`s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p` into a plain-mode choreography
`(StmtIn × In.Data) → PlainChoreo P Q (StmtOut × Out.Data) p.toPlain`.

By threading concrete oracle bundle data `d : c.bundle.Data` through the recursion, every
`.sendOracleInterface` node erases definitionally to `.send` on `p.toPlain` with zero casts.

It also proves the erasure commutation square:
* `Choreo.toPlain_oracleVerifier_eq_verifier_erase`:
  `(Choreo.oracleVerifier s).toPlain = Choreo.verifier (Choreo.erase s)`.
* `Choreo.prover_erase`:
  `Choreo.prover (Choreo.erase s) (stmt, inData) wit =
    p.classicalProverToPlain (Choreo.oracleProver s stmt inData wit)`.
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

namespace Choreo

/-! ### Oracle erasure -/

/-- Emit a list of already-evaluated checks as `.guard` steps in a plain choreography. -/
def emitChecks {P Q α : Type} {p : Protocol} :
    List VerifierCheck → PlainChoreo P Q α p → PlainChoreo P Q α p
  | [], k => k
  | chk :: cs, k => .guard chk.name chk.holds (emitChecks cs k)

@[simp] theorem eval_emitChecks {P Q α : Type} {p : Protocol}
    (cs : List VerifierCheck) (k : PlainChoreo P Q α p) (tr : Transcript p) :
    (emitChecks cs k).eval () tr =
      let ev := k.eval () tr
      (cs ++ ev.1, ev.2.1, ev.2.2) := by
  induction cs with
  | nil => rfl
  | cons _ _ ih =>
      simp only [emitChecks, eval, ih, List.cons_append]

private theorem toProverStrategy_emitChecks {P Q α : Type} {p : Protocol} :
    (cs : List VerifierCheck) → (k : PlainChoreo P Q α p) → (q : P) →
    (emitChecks cs k).toProverStrategy q () = k.toProverStrategy q ()
  | [], _, _ => rfl
  | _ :: cs, k, q => toProverStrategy_emitChecks cs k q

/-- Codomain type family for `eraseAuxMode`. The `.plain` branch returns `PUnit.{2}` because
plain scripts never invoke the oracle worker; the worker stays public because `eraseAux` exposes
it. -/
def EraseAuxCod (c : OracleScope) (Out : OracleBundle) (P Q StmtOut : Type) :
    (m : Mode) → m.Tree → Type 1
  | .plain, _ => PUnit.{2}
  | .oracle, p => c.bundle.Data → PlainChoreo P Q (StmtOut × Out.Data) (OracleProtocol.toPlain p)

/-- Mode-indexed worker for `eraseAux` enabling structural recursion on `Choreo`. Public because
`eraseAux` is `@[expose]`; plain scripts never invoke it. -/
def eraseAuxMode {Out : OracleBundle} {P Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → EraseAuxCod c Out P Q StmtOut m p
  | .plain, _, _, _ => PUnit.unit
  | .oracle, _, _, .finish fwdMap body => fun d =>
      let (cs, out) := body.eval d
      emitChecks cs (plainDone (out, fwdMap.f d))
  | .oracle, _, _, .send X msg k => fun d =>
      .send X (fun pState _ => msg pState d) fun x => eraseAuxMode (k x) d
  | .oracle, c, _, .sendOracleInterface X I msg k => fun d =>
      .send X (fun pState _ => (fun (x, p') => ⟨x, p'⟩) <$> msg pState d) fun x =>
        eraseAuxMode (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x)
  | .oracle, _, _, .challenge C k => fun d =>
      .challenge C fun ch => eraseAuxMode (k ch) d
  | .oracle, _, _, .proverStep step k => fun d =>
      .proverStep (fun pState _ => step pState d) (eraseAuxMode k d)
  | .oracle, _, _, .guard name ok k => fun d =>
      .guard name ok (eraseAuxMode k d)
  | .oracle, _, _, .verifierStep prog k => fun d =>
      let (cs, a) := prog.eval d
      emitChecks cs (eraseAuxMode (k a) d)

/-- Erase oracle handles from an oracle-mode `Choreo` by threading concrete scope data
`d : c.bundle.Data`. Every `.sendOracleInterface` erases definitionally to `.send` on
`p.toPlain`. -/
def eraseAux {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
    {p : OracleProtocol}
    (s : Choreo .oracle c Out P Q StmtOut p) (d : c.bundle.Data) :
    PlainChoreo P Q (StmtOut × Out.Data) p.toPlain :=
  eraseAuxMode s d

/-- Erase oracle handles from a top-level oracle-mode `Choreo` specification, pairing the input
statement with the input oracle data. -/
def erase {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocol}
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
        (s.eraseAux d).eval () (OracleProtocol.toPlainTranscript p tr) =
          ((s.eval d tr).1, (s.eval d tr).2, ())

private theorem eval_eraseAuxMode {Out : OracleBundle} {P Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    (s : Choreo m c Out P Q StmtOut p) →
    EvalEraseAuxProp Out P Q StmtOut s
  | .plain, _, _, _ => trivial
  | .oracle, _, _, .finish _ _ => fun _ ⟨⟩ => by
      dsimp only [eraseAux, eraseAuxMode, OracleProtocol.toPlain, OracleProtocol.toPlainTranscript]
      rw [eval_emitChecks]
      simp only [eval, VerifierComp.eval_pure, List.append_nil]
  | .oracle, _, _, .send _ _ k => fun d ⟨x, tr⟩ => eval_eraseAuxMode (k x) d tr
  | .oracle, c, _, .sendOracleInterface X I _ k => fun d ⟨x, tr⟩ =>
      eval_eraseAuxMode (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x) tr
  | .oracle, _, _, .challenge _ k => fun d ⟨ch, tr⟩ => eval_eraseAuxMode (k ch) d tr
  | .oracle, _, _, .proverStep _ k => fun d tr => eval_eraseAuxMode k d tr
  | .oracle, _, _, .guard _ _ k => fun d tr => by
      have ih := eval_eraseAuxMode k d tr
      dsimp only [eraseAux, eraseAuxMode] at ih ⊢
      simp only [eval, ih]
  | .oracle, _, _, .verifierStep prog k => fun d tr => by
      have ih := eval_eraseAuxMode (k (prog.eval d).2) d tr
      dsimp only [eraseAux, eraseAuxMode] at ih ⊢
      rw [eval_emitChecks, ih]
      rfl

/-- `eval` of `s.eraseAux d` on `p.toPlainTranscript tr` computes the same checks and output
`(StmtOut × Out.Data)` as `s.eval d tr`. -/
theorem eval_eraseAux {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
    {p : OracleProtocol}
    (s : Choreo .oracle c Out P Q StmtOut p) (d : c.bundle.Data)
    (tr : OracleTranscript p) :
    (s.eraseAux d).eval () (p.toPlainTranscript tr) =
      ((s.eval d tr).1, (s.eval d tr).2, ()) :=
  eval_eraseAuxMode s d tr

/-- **Verifier Erasure Commutation**: `(Choreo.oracleVerifier s).toPlain` equals
`Choreo.verifier (Choreo.erase s)`. -/
theorem toPlain_oracleVerifier_eq_verifier_erase
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocol}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) :
    (oracleVerifier s).toPlain = verifier (erase s) := by
  refine congrArg Verifier.mk ?_
  funext ⟨stmt, inData⟩ tr
  apply congrArg OptionT.mk
  apply congrArg pure
  change (oracleVerifier s).decisionOn (stmt, inData) (p.ofPlainTranscript tr) =
    if ((s stmt).eraseAux inData |>.eval () tr).1.all VerifierCheck.holds then
      some ((s stmt).eraseAux inData |>.eval () tr).2.1
    else none
  rw [oracleVerifier_decisionOn_eq]
  have hev := eval_eraseAux (s stmt) inData (p.ofPlainTranscript tr)
  rw [OracleProtocol.toPlainTranscript_ofPlainTranscript] at hev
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
    {p : OracleProtocol} {Out : OracleTranscript p → Type}
    (comp : OracleComp spec (OracleProverStrategy spec p Out)) :
    p.focalToPlain (Strategy.joinSlot comp) =
      Strategy.joinSlot (p.focalToPlain <$> comp) := by
  cases p with
  | pure _ =>
      dsimp only [OracleProtocol.focalToPlain, OracleProtocol.toPlain, Strategy.joinSlot]
      rw [bind_map_left]
  | liftBind a next =>
      cases a with
      | message _ =>
          dsimp only [OracleProtocol.focalToPlain, OracleProtocol.toPlain, Strategy.joinSlot]
          rw [bind_map_left]
          exact _root_.map_bind _ _ _
      | challenge _ =>
          dsimp only [OracleProtocol.focalToPlain, OracleProtocol.toPlain, Strategy.joinSlot]
          rw [bind_map_left]
          exact _root_.map_bind _ _ _
      | oracle _ _ =>
          dsimp only [OracleProtocol.focalToPlain, OracleProtocol.toPlain, Strategy.joinSlot]
          rw [bind_map_left]
          exact _root_.map_bind _ _ _

private def ToProverStrategyEraseAuxProp (Out : OracleBundle) (P Q StmtOut : Type) :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → Prop
  | .plain, _, _, _ => True
  | .oracle, c, p, s =>
      ∀ (d : c.bundle.Data) (pState : P),
        Strategy.mapOutput (fun _ => stripUnit) ((s.eraseAux d).toProverStrategy pState ()) =
          OracleProtocol.focalToPlain p (s.toProverStrategy pState d)

private theorem toProverStrategy_eraseAuxMode {Out : OracleBundle} {Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {P : Type} → {p : m.Tree} →
    (s : Choreo m c Out P Q StmtOut p) →
    ToProverStrategyEraseAuxProp Out P Q StmtOut s
  | .plain, _, _, _, _ => trivial
  | .oracle, _, _, _, .finish fwdMap body => fun d q => by
      dsimp only [eraseAux, eraseAuxMode, OracleProtocol.toPlain, OracleProtocol.focalToPlain]
      rw [toProverStrategy_emitChecks]
      simp only [toProverStrategy, Strategy.mapOutput, PureEnd.mapOutput,
        LawfulApplicative.map_pure, stripUnit]
      rfl
  | .oracle, _, _, _, .send _ msg k => fun d pState => by
      have ih := fun x p' => toProverStrategy_eraseAuxMode (k x) d p'
      dsimp only [eraseAux, eraseAuxMode, OracleProtocol.toPlain,
        OracleProtocol.focalToPlain] at ih ⊢
      simp only [toProverStrategy, Strategy.mapOutput, PureEnd.mapOutput,
        Choice.map, owner, plainRoles, _root_.map_bind, LawfulApplicative.map_pure]
      refine bind_congr fun ⟨x, p'⟩ => ?_
      exact congrArg pure (congrArg (Sigma.mk x) (ih x p'))
  | .oracle, c, _, _, .sendOracleInterface X I msg k => fun d pState => by
      have ih := fun x p' =>
        toProverStrategy_eraseAuxMode (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x) p'
      dsimp only [eraseAux, eraseAuxMode, OracleProtocol.toPlain,
        OracleProtocol.focalToPlain] at ih ⊢
      simp only [toProverStrategy, Strategy.mapOutput, PureEnd.mapOutput,
        Choice.map, owner, plainRoles, _root_.map_bind, bind_map_left, LawfulApplicative.map_pure]
      refine bind_congr fun (x, p') => ?_
      exact congrArg pure (congrArg (Sigma.mk x) (ih x p'))
  | .oracle, _, _, _, .challenge _ k => fun d pState => by
      have ih := fun ch => toProverStrategy_eraseAuxMode (k ch) d pState
      dsimp only [eraseAux, eraseAuxMode, OracleProtocol.toPlain,
        OracleProtocol.focalToPlain] at ih ⊢
      simp only [toProverStrategy, Strategy.mapOutput, PureEnd.mapOutput,
        Choice.map, owner, plainRoles, LawfulApplicative.map_pure]
      exact congrArg pure (funext fun ch => ih ch)
  | .oracle, _, _, _, .proverStep step k => fun d pState => by
      have ih := fun p' => toProverStrategy_eraseAuxMode k d p'
      dsimp only [eraseAux, eraseAuxMode] at ih ⊢
      simp only [toProverStrategy, mapOutput_joinSlot, focalToPlain_joinSlot, _root_.map_bind,
        LawfulApplicative.map_pure]
      congr 1
      refine bind_congr fun p' => ?_
      exact congrArg pure (ih p')
  | .oracle, _, _, _, .guard _ _ k => fun d pState =>
      toProverStrategy_eraseAuxMode k d pState
  | .oracle, _, _, _, .verifierStep prog k => fun d pState => by
      have ih := toProverStrategy_eraseAuxMode (k (prog.eval d).2) d pState
      dsimp only [eraseAux, eraseAuxMode] at ih ⊢
      rw [toProverStrategy_emitChecks]
      exact ih

private theorem toProverStrategy_eraseAux
    {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type} {p : OracleProtocol}
    (s : Choreo .oracle c Out P Q StmtOut p) (d : c.bundle.Data) (pState : P) :
    Strategy.mapOutput (fun _ => stripUnit) ((s.eraseAux d).toProverStrategy pState ()) =
      p.focalToPlain (s.toProverStrategy pState d) :=
  toProverStrategy_eraseAuxMode s d pState

/-- **Prover Erasure Commutation**: `Choreo.prover (Choreo.erase s)` matches
`OracleProtocol.classicalProverToPlain (Choreo.oracleProver s ...)`. -/
theorem prover_erase
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocol}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (wit : P) :
    prover (erase s) (stmt, inData) wit =
      p.classicalProverToPlain (oracleProver s stmt inData wit) := by
  unfold prover erase oracleProver OracleProtocol.classicalProverToPlain
  dsimp only
  change Strategy.mapOutput (fun _ => stripUnit) _ = _
  rw [← Generic.ProverStrategy.simulate_mapOutput, ← OracleProtocol.simulate_focalToPlain,
    toProverStrategy_eraseAux]

end Choreo

end Interactive
