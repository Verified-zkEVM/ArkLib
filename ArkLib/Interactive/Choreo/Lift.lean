/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.Interactive.Oracle.LiftContext
public import ArkLib.Interactive.Security.Agreement

/-!
# Lifting a script into a larger context

This module lifts a script written for a small context into a larger one, without changing its
protocol. A context has three parts that the script sees: the input statement and input oracles,
the output statement, and the prover's private state. `Choreo.liftContext s L` runs `s` in an
outer context through the lift `L : Choreo.ContextLift …`. The lift projects the outer input to
the inner input, lifts the inner output statement back out, and reads and updates the outer
prover state. The lifted script is an ordinary script: a `protocol` block runs it with
`run x ← (s).liftContext L`.

The lift is built from three smaller combinators, each with its own laws.

* The state frame `Choreo.frame F s` carries an extra state component of type `F` through every
  prover step of `s`. The state lens `Choreo.liftState s get put` reads the inner state from the
  outer one with `get` and writes the inner final state back with `put`.
* The output-statement map `Choreo.mapStmt f s` applies `f` to the output statement of `s`.
* `Choreo.mapBundle` (from `Basic.lean`) answers the inner input oracles from the outer
  ones.

## Main definitions

* `Choreo.frame`, `Choreo.mapFinalState`, `Choreo.liftState`: the state frame, a map of the final
  state, and the state lens built from the two.
* `Choreo.mapStmt`: the output-statement map.
* `Choreo.ContextLift`: the data of a lift, with `ContextLift.ofState` for a lift that changes the
  prover state only.
* `Choreo.ContextLift.toOracleStatementLens`, `Choreo.ContextLift.toWitnessLens`: the lift read
  as the statement lens and the witness lens of `ArkLib.Interactive.Oracle.LiftContext`.
* `Choreo.liftContext`, with the aliases `OracleScript.liftContext` and `PlainScript.liftContext`
  for dot notation on script types.

## Main statements

* `Choreo.toPublic_liftState`, `Choreo.oracleVerifier_liftState`, `Choreo.verifier_liftState`: the
  state lens leaves the verifier's part unchanged.
* `Choreo.eval_liftState`, `Choreo.eval_mapStmt`, `Choreo.eval_liftContext`: evaluation laws.
* `Choreo.jointRunAux_liftState`, `Choreo.jointRunAux_mapStmt`, `Choreo.jointRun_liftContext`:
  the joint run of each combinator is a map of the joint run of the inner script.
* `Choreo.oracleVerifier_mapStmt_decisionOn`, `Choreo.oracleVerifier_mapStmt_run`: the oracle
  verifier of `mapStmt f s` maps the decision of the oracle verifier of `s` by `f`.
* `Choreo.oracleVerifier_liftContext_agrees`: the oracle verifier of the lifted script agrees with
  `OracleVerifier.liftContext` of the oracle verifier of `s` along `L.toOracleStatementLens`.
* `Choreo.oracleReduction_liftContext_runOutcome`: the run of the lifted oracle reduction is the
  run of the lifted verifier against `Generic.ProverStrategy.liftContext` of the prover of `s`.
* `Choreo.liftContext_nonAdaptiveSoundness`, `Choreo.liftContext_rbrSoundnessUsing`,
  `Choreo.liftContext_rbrKnowledgeSoundnessPrefixDraw`, `Choreo.liftContext_completeness`: security
  of the lifted oracle reduction from security of the inner one, through the transfer theorems of
  `ArkLib.Interactive.Oracle.LiftContext`.
* `Choreo.PerfectlyComplete.liftState`, `Choreo.PerfectlyComplete.liftContext` and their
  `_induced` forms: perfect completeness of the lifts, in both modes.

## Implementation notes

`liftContext s L` is `((s (L.proj x)).mapStmt (L.lift x)).liftState (L.get x) (L.put x)`, with the
input oracles mapped by `(L.oracles x)`. Each step preserves the verifier's part up to the output
map. For this reason the oracle verifier of the lift agrees with `OracleVerifier.liftContext`, and
the transfer theorems apply unchanged.

The lift data maps to the lenses of `ArkLib.Interactive.Oracle.LiftContext` as follows.

* `OracleStatementLens`: the statement part is `⟨L.proj, fun x _ t => L.lift x t⟩`, the input
  oracles are projected by `L.oracles`, and the output oracles pass through
  (`OracleMap.snd In Out`).
* `WitnessLens`: the witness projection is `L.get` and the witness lift sends the outer state `w`
  and the inner output `(o, q)` to `((L.lift x o.1.1, o.1.2), L.put x w o.2)`.

The following are intended, not existing.

* A plain-mode bridge from `Choreo.verifier (liftContext s L)` to `Verifier.liftContext`.
* An output route over the outer input oracles and the inner output oracles. The output oracles
  of the lifted script are those of `s`, and the next `run` sees that bundle alone. A lift that
  projects the input oracles to a smaller bundle cannot hand the discarded outer oracles on.
* A lift whose statement map depends on the transcript path.
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

/-! ### State frame -/

/-- **The state frame.** `s.frame F` runs `s` with an extra component of type `F` in the prover's
private state. Every prover step of `s` acts on the first component and carries the second one
unchanged, and the verifier's part is that of `s`. -/
def frame (F : Type) : {m : Mode} → {c : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → Choreo m c Out (P × F) (Q × F) StmtOut p
  | _, _, _, _, _, _, _, .finish outputOracles decision => .finish outputOracles decision
  | _, _, _, _, _, _, _, @send _ _ _ _ _ _ X P' _ msg k =>
      .send (P' := fun x => P' x × F) X
        (fun pf d => (fun r => (⟨r.1, (r.2, pf.2)⟩ : (x : X) × (P' x × F))) <$> msg pf.1 d)
        fun x => (k x).frame F
  | _, _, _, _, _, _, _, @sendOracle _ _ _ _ _ X I P' _ msg k =>
      .sendOracle (P' := P' × F) X I (fun pf d => (fun r => (r.1, (r.2, pf.2))) <$> msg pf.1 d)
        fun h => (k h).frame F
  | _, _, _, _, _, _, _, .challenge C k => .challenge C fun ch => (k ch).frame F
  | _, _, _, _, _, _, _, .proverUpdate step k =>
      .proverUpdate (fun pf d => (·, pf.2) <$> step pf.1 d) (k.frame F)
  | _, _, _, _, _, _, _, .verifierRun prog k => .verifierRun prog fun a => (k a).frame F

/-- **The final-state map.** `s.mapFinalState g` is `s` with one more prover step before its
`finish` leaf, which applies `g` to the prover's final private state. -/
def mapFinalState {Q Q' : Type} (g : Q → Q') : {m : Mode} → {c : OracleScope} →
    {Out : OracleBundle} → {P StmtOut : Type} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → Choreo m c Out P Q' StmtOut p
  | _, _, _, _, _, _, .finish outputOracles decision =>
      .proverUpdate (fun q _ => pure (g q)) (.finish outputOracles decision)
  | _, _, _, _, _, _, .send X msg k => .send X msg fun x => (k x).mapFinalState g
  | _, _, _, _, _, _, .sendOracle X I msg k => .sendOracle X I msg fun h => (k h).mapFinalState g
  | _, _, _, _, _, _, .challenge C k => .challenge C fun ch => (k ch).mapFinalState g
  | _, _, _, _, _, _, .proverUpdate step k => .proverUpdate step (k.mapFinalState g)
  | _, _, _, _, _, _, .verifierRun prog k => .verifierRun prog fun a => (k a).mapFinalState g

/-- **The state lens.** `s.liftState get put` runs `s` on a prover whose private state has type
`W`. It starts `s` from `get w` and keeps `w` in a frame. At the end it combines `w` and the final
state `q` of `s` into `put w q`. It is the frame `s.frame W` between two prover steps. -/
def liftState {m : Mode} {c : OracleScope} {Out : OracleBundle} {P Q StmtOut W W' : Type}
    {p : m.Tree} (s : Choreo m c Out P Q StmtOut p) (get : W → P) (put : W → Q → W') :
    Choreo m c Out W W' StmtOut p :=
  .proverUpdate (fun w _ => pure (get w, w)) ((s.frame W).mapFinalState fun qw => put qw.2 qw.1)

/-! ### Output-statement map -/

/-- **The output-statement map.** `s.mapStmt f` is `s` with its output statement mapped by `f`:
the decision `decision` of its `finish` leaf becomes `f <$> decision`. -/
def mapStmt {StmtOut StmtOut' : Type} (f : StmtOut → StmtOut') : {m : Mode} →
    {c : OracleScope} → {Out : OracleBundle} → {P Q : Type} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → Choreo m c Out P Q StmtOut' p
  | _, _, _, _, _, _, .finish outputOracles decision => .finish outputOracles (f <$> decision)
  | _, _, _, _, _, _, .send X msg k => .send X msg fun x => (k x).mapStmt f
  | _, _, _, _, _, _, .sendOracle X I msg k => .sendOracle X I msg fun h => (k h).mapStmt f
  | _, _, _, _, _, _, .challenge C k => .challenge C fun ch => (k ch).mapStmt f
  | _, _, _, _, _, _, .proverUpdate step k => .proverUpdate step (k.mapStmt f)
  | _, _, _, _, _, _, .verifierRun prog k => .verifierRun prog fun a => (k a).mapStmt f

/-! ### The verifier's part is unchanged -/

/-- The frame does not change the public part. -/
@[simp]
theorem toPublic_frame (F : Type) : {m : Mode} → {c : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} → (s : Choreo m c Out P Q StmtOut p) →
    (s.frame F).toPublic = s.toPublic
  | _, _, _, _, _, _, _, .finish _ _ => rfl
  | _, _, _, _, _, _, _, .send X _ k =>
      congrArg (Public.send X) (funext fun x => toPublic_frame F (k x))
  | _, _, _, _, _, _, _, .sendOracle X I _ k =>
      congrArg (Public.sendOracle X I) (funext fun h => toPublic_frame F (k h))
  | _, _, _, _, _, _, _, .challenge C k =>
      congrArg (Public.challenge C) (funext fun ch => toPublic_frame F (k ch))
  | _, _, _, _, _, _, _, .proverUpdate _ k => toPublic_frame F k
  | _, _, _, _, _, _, _, .verifierRun prog k =>
      congrArg (Public.verifierRun prog) (funext fun a => toPublic_frame F (k a))

/-- The final-state map does not change the public part. -/
@[simp]
theorem toPublic_mapFinalState {Q Q' : Type} (g : Q → Q') : {m : Mode} → {c : OracleScope} →
    {Out : OracleBundle} → {P StmtOut : Type} → {p : m.Tree} →
    (s : Choreo m c Out P Q StmtOut p) → (s.mapFinalState g).toPublic = s.toPublic
  | _, _, _, _, _, _, .finish _ _ => rfl
  | _, _, _, _, _, _, .send X _ k =>
      congrArg (Public.send X) (funext fun x => toPublic_mapFinalState g (k x))
  | _, _, _, _, _, _, .sendOracle X I _ k =>
      congrArg (Public.sendOracle X I) (funext fun h => toPublic_mapFinalState g (k h))
  | _, _, _, _, _, _, .challenge C k =>
      congrArg (Public.challenge C) (funext fun ch => toPublic_mapFinalState g (k ch))
  | _, _, _, _, _, _, .proverUpdate _ k => toPublic_mapFinalState g k
  | _, _, _, _, _, _, .verifierRun prog k =>
      congrArg (Public.verifierRun prog) (funext fun a => toPublic_mapFinalState g (k a))

/-- The state lens does not change the public part. -/
@[simp]
theorem toPublic_liftState {m : Mode} {c : OracleScope} {Out : OracleBundle}
    {P Q StmtOut W W' : Type} {p : m.Tree} (s : Choreo m c Out P Q StmtOut p) (get : W → P)
    (put : W → Q → W') : (s.liftState get put).toPublic = s.toPublic := by
  simp only [liftState, toPublic, toPublic_mapFinalState, toPublic_frame]

/-! ### Evaluation -/

/-- The frame evaluates as the script does. -/
@[simp]
theorem eval_frame (F : Type) {m : Mode} {c : OracleScope} {Out : OracleBundle}
    {P Q StmtOut : Type} {p : m.Tree} (s : Choreo m c Out P Q StmtOut p) (d : c.bundle.Data)
    (tr : Generic.Transcript m.roles p) : (s.frame F).eval d tr = s.eval d tr := by
  rw [← eval_toPublic, toPublic_frame, eval_toPublic]

/-- The final-state map evaluates as the script does. -/
@[simp]
theorem eval_mapFinalState {Q Q' : Type} (g : Q → Q') {m : Mode} {c : OracleScope}
    {Out : OracleBundle} {P StmtOut : Type} {p : m.Tree} (s : Choreo m c Out P Q StmtOut p)
    (d : c.bundle.Data) (tr : Generic.Transcript m.roles p) :
    (s.mapFinalState g).eval d tr = s.eval d tr := by
  rw [← eval_toPublic, toPublic_mapFinalState, eval_toPublic]

/-- The state lens evaluates as the script does. -/
@[simp]
theorem eval_liftState {m : Mode} {c : OracleScope} {Out : OracleBundle}
    {P Q StmtOut W W' : Type} {p : m.Tree} (s : Choreo m c Out P Q StmtOut p) (get : W → P)
    (put : W → Q → W') (d : c.bundle.Data) (tr : Generic.Transcript m.roles p) :
    (s.liftState get put).eval d tr = s.eval d tr := by
  rw [← eval_toPublic, toPublic_liftState, eval_toPublic]

/-- `eval` of `s.mapStmt f` has the checks and output oracle data of `eval` of `s`, and the
output statement of `s` mapped by `f`. -/
@[simp]
theorem eval_mapStmt {StmtOut StmtOut' : Type} (f : StmtOut → StmtOut') : {m : Mode} →
    {c : OracleScope} → {Out : OracleBundle} → {P Q : Type} → {p : m.Tree} →
    (s : Choreo m c Out P Q StmtOut p) → (d : c.bundle.Data) →
    (tr : Generic.Transcript m.roles p) →
    (s.mapStmt f).eval d tr = ((s.eval d tr).1, f (s.eval d tr).2.1, (s.eval d tr).2.2)
  | _, _, _, _, _, _, .finish _ _, d, _ => by
      simp only [mapStmt, eval, VerifierComp.eval_map]
  | .plain, _, _, _, _, _, .send _ _ k, d, ⟨x, tr⟩ => eval_mapStmt f (k x) d tr
  | .oracle, _, _, _, _, _, .send _ _ k, d, ⟨x, tr⟩ => eval_mapStmt f (k x) d tr
  | .oracle, c, _, _, _, _, .sendOracle X I _ k, d, ⟨x, tr⟩ =>
      eval_mapStmt f (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x) tr
  | .plain, _, _, _, _, _, .challenge _ k, d, ⟨ch, tr⟩ => eval_mapStmt f (k ch) d tr
  | .oracle, _, _, _, _, _, .challenge _ k, d, ⟨ch, tr⟩ => eval_mapStmt f (k ch) d tr
  | _, _, _, _, _, _, .proverUpdate _ k, d, tr => eval_mapStmt f k d tr
  | _, _, _, _, _, _, .verifierRun prog k, d, tr => by
      simp only [mapStmt, eval, eval_mapStmt f (k _) d tr]

/-! ### Joint runs -/

/-- **Joint run of a frame.** The joint run of `s.frame F` from the state `(pState, f)` is the
joint run of `s` from `pState`, with `f` carried in the prover's final state. -/
theorem jointRunAux_frame (F : Type) : {m : Mode} → {c : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} → (s : Choreo m c Out P Q StmtOut p) →
    (pState : P) → (f : F) → (d : c.bundle.Data) → (ok : Bool) →
    (s.frame F).jointRunAux (pState, f) d ok =
      (fun o => ⟨o.1, (o.2.1.1, (o.2.1.2, f)), o.2.2⟩) <$> s.jointRunAux pState d ok
  | _, _, _, _, _, _, _, .finish _ _, _, _, _, _ => by
      simp only [frame, jointRunAux, LawfulApplicative.map_pure]
  | .plain, _, _, _, _, _, _, .send X msg k, pState, f, d, ok => by
      simp only [frame, jointRunAux, liftUnif, simulateQ_map, bind_map_left, _root_.map_bind]
      refine bind_congr fun r => ?_
      obtain ⟨x, p'⟩ := r
      simp only [jointRunAux_frame F (k x) p' f d ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | .oracle, _, _, _, _, _, _, .send X msg k, pState, f, d, ok => by
      simp only [frame, jointRunAux, liftUnif, simulateQ_map, bind_map_left, _root_.map_bind]
      refine bind_congr fun r => ?_
      obtain ⟨x, p'⟩ := r
      simp only [jointRunAux_frame F (k x) p' f d ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | .oracle, c, _, _, _, _, _, .sendOracle X I msg k, pState, f, d, ok => by
      simp only [frame, jointRunAux, liftUnif, simulateQ_map, bind_map_left, _root_.map_bind]
      refine bind_congr fun r => ?_
      obtain ⟨x, p'⟩ := r
      simp only [jointRunAux_frame F (k (OracleMap.snd c.bundle (OracleBundle.of X I))) p' f
        (d, x) ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | .plain, _, _, _, _, _, _, .challenge C k, pState, f, d, ok => by
      simp only [frame, jointRunAux, _root_.map_bind]
      refine bind_congr fun ch => ?_
      simp only [jointRunAux_frame F (k ch) pState f d ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | .oracle, _, _, _, _, _, _, .challenge C k, pState, f, d, ok => by
      simp only [frame, jointRunAux, _root_.map_bind]
      refine bind_congr fun ch => ?_
      simp only [jointRunAux_frame F (k ch) pState f d ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | _, _, _, _, _, _, _, .proverUpdate step k, pState, f, d, ok => by
      simp only [frame, jointRunAux, liftUnif, simulateQ_map, bind_map_left, _root_.map_bind]
      exact bind_congr fun p' => jointRunAux_frame F k p' f d ok
  | _, _, _, _, _, _, _, .verifierRun prog k, pState, f, d, ok => by
      simp only [frame, jointRunAux]
      exact jointRunAux_frame F _ pState f d _

/-- **Joint run of a final-state map.** The joint run of `s.mapFinalState g` is the joint run of
`s` with `g` applied to the prover's final state. -/
theorem jointRunAux_mapFinalState {Q Q' : Type} (g : Q → Q') : {m : Mode} → {c : OracleScope} →
    {Out : OracleBundle} → {P StmtOut : Type} → {p : m.Tree} →
    (s : Choreo m c Out P Q StmtOut p) → (pState : P) → (d : c.bundle.Data) → (ok : Bool) →
    (s.mapFinalState g).jointRunAux pState d ok =
      (fun o => ⟨o.1, (o.2.1.1, g o.2.1.2), o.2.2⟩) <$> s.jointRunAux pState d ok
  | _, _, _, _, _, _, .finish _ _, _, _, _ => by
      simp only [mapFinalState, jointRunAux, liftUnif_pure, LawfulMonad.pure_bind,
        LawfulApplicative.map_pure]
  | .plain, _, _, _, _, _, .send X msg k, pState, d, ok => by
      simp only [mapFinalState, jointRunAux, _root_.map_bind]
      refine bind_congr fun r => ?_
      obtain ⟨x, p'⟩ := r
      simp only [jointRunAux_mapFinalState g (k x) p' d ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | .oracle, _, _, _, _, _, .send X msg k, pState, d, ok => by
      simp only [mapFinalState, jointRunAux, _root_.map_bind]
      refine bind_congr fun r => ?_
      obtain ⟨x, p'⟩ := r
      simp only [jointRunAux_mapFinalState g (k x) p' d ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | .oracle, c, _, _, _, _, .sendOracle X I msg k, pState, d, ok => by
      simp only [mapFinalState, jointRunAux, _root_.map_bind]
      refine bind_congr fun r => ?_
      obtain ⟨x, p'⟩ := r
      simp only [jointRunAux_mapFinalState g (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
        p' (d, x) ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | .plain, _, _, _, _, _, .challenge C k, pState, d, ok => by
      simp only [mapFinalState, jointRunAux, _root_.map_bind]
      refine bind_congr fun ch => ?_
      simp only [jointRunAux_mapFinalState g (k ch) pState d ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | .oracle, _, _, _, _, _, .challenge C k, pState, d, ok => by
      simp only [mapFinalState, jointRunAux, _root_.map_bind]
      refine bind_congr fun ch => ?_
      simp only [jointRunAux_mapFinalState g (k ch) pState d ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | _, _, _, _, _, _, .proverUpdate step k, pState, d, ok => by
      simp only [mapFinalState, jointRunAux, _root_.map_bind]
      exact bind_congr fun p' => jointRunAux_mapFinalState g k p' d ok
  | _, _, _, _, _, _, .verifierRun prog k, pState, d, ok => by
      simp only [mapFinalState, jointRunAux]
      exact jointRunAux_mapFinalState g _ pState d _

/-- **Joint run of a state lens.** The joint run of `s.liftState get put` from the state `w` is the
joint run of `s` from `get w`, with the prover's final state `q` replaced by `put w q`. -/
theorem jointRunAux_liftState {m : Mode} {c : OracleScope} {Out : OracleBundle}
    {P Q StmtOut W W' : Type} {p : m.Tree} (s : Choreo m c Out P Q StmtOut p) (get : W → P)
    (put : W → Q → W') (w : W) (d : c.bundle.Data) (ok : Bool) :
    (s.liftState get put).jointRunAux w d ok =
      (fun o => ⟨o.1, (o.2.1.1, put w o.2.1.2), o.2.2⟩) <$> s.jointRunAux (get w) d ok := by
  rw [liftState, jointRunAux_proverUpdate, liftUnif_pure, LawfulMonad.pure_bind,
    jointRunAux_mapFinalState, jointRunAux_frame, Functor.map_map]

/-- **Joint run of an output-statement map.** The joint run of `s.mapStmt f` is the joint run of
`s` with `f` applied to the output statement, in the prover's output and in the verdict. -/
theorem jointRunAux_mapStmt {StmtOut StmtOut' : Type} (f : StmtOut → StmtOut') : {m : Mode} →
    {c : OracleScope} → {Out : OracleBundle} → {P Q : Type} → {p : m.Tree} →
    (s : Choreo m c Out P Q StmtOut p) → (pState : P) → (d : c.bundle.Data) → (ok : Bool) →
    (s.mapStmt f).jointRunAux pState d ok =
      (fun o => ⟨o.1, ((f o.2.1.1.1, o.2.1.1.2), o.2.1.2),
        o.2.2.map fun r => (f r.1, r.2)⟩) <$> s.jointRunAux pState d ok
  | _, _, _, _, _, _, .finish _ _, _, d, ok => by
      simp only [mapStmt, jointRunAux, VerifierComp.eval_map, LawfulApplicative.map_pure]
      split <;> rfl
  | .plain, _, _, _, _, _, .send X msg k, pState, d, ok => by
      simp only [mapStmt, jointRunAux, _root_.map_bind]
      refine bind_congr fun r => ?_
      obtain ⟨x, p'⟩ := r
      simp only [jointRunAux_mapStmt f (k x) p' d ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | .oracle, _, _, _, _, _, .send X msg k, pState, d, ok => by
      simp only [mapStmt, jointRunAux, _root_.map_bind]
      refine bind_congr fun r => ?_
      obtain ⟨x, p'⟩ := r
      simp only [jointRunAux_mapStmt f (k x) p' d ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | .oracle, c, _, _, _, _, .sendOracle X I msg k, pState, d, ok => by
      simp only [mapStmt, jointRunAux, _root_.map_bind]
      refine bind_congr fun r => ?_
      obtain ⟨x, p'⟩ := r
      simp only [jointRunAux_mapStmt f (k (OracleMap.snd c.bundle (OracleBundle.of X I))) p'
        (d, x) ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | .plain, _, _, _, _, _, .challenge C k, pState, d, ok => by
      simp only [mapStmt, jointRunAux, _root_.map_bind]
      refine bind_congr fun ch => ?_
      simp only [jointRunAux_mapStmt f (k ch) pState d ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | .oracle, _, _, _, _, _, .challenge C k, pState, d, ok => by
      simp only [mapStmt, jointRunAux, _root_.map_bind]
      refine bind_congr fun ch => ?_
      simp only [jointRunAux_mapStmt f (k ch) pState d ok, simulateQ_map, bind_map_left,
        LawfulApplicative.map_pure]
  | _, _, _, _, _, _, .proverUpdate step k, pState, d, ok => by
      simp only [mapStmt, jointRunAux, _root_.map_bind]
      exact bind_congr fun p' => jointRunAux_mapStmt f k p' d ok
  | _, _, _, _, _, _, .verifierRun prog k, pState, d, ok => by
      simp only [mapStmt, jointRunAux]
      exact jointRunAux_mapStmt f _ pState d _

/-! ### Verifiers of a state lens -/

/-- The frame leaves the oracle verifier of a script family unchanged. -/
@[simp]
theorem oracleVerifier_frame (F : Type) {In Out : OracleBundle} {StmtIn P Q StmtOut : Type}
    {p : OracleProtocolSpec} (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) :
    oracleVerifier (fun x => (s x).frame F) = oracleVerifier s := by
  simp only [oracleVerifier, toPublic_frame]

/-- The state lens leaves the oracle verifier of a script family unchanged. -/
@[simp]
theorem oracleVerifier_liftState {In Out : OracleBundle} {StmtIn P Q StmtOut W W' : Type}
    {p : OracleProtocolSpec} (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (get : W → P) (put : W → Q → W') :
    oracleVerifier (fun x => (s x).liftState get put) = oracleVerifier s := by
  simp only [oracleVerifier, toPublic_liftState]

/-- The frame leaves the plain verifier of a script family unchanged. -/
@[simp]
theorem verifier_frame (F : Type) {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p) :
    verifier (fun x => (s x).frame F) = verifier s := by
  simp only [verifier, toPublic_frame]

/-- The state lens leaves the plain verifier of a script family unchanged. -/
@[simp]
theorem verifier_liftState {StmtIn P Q StmtOut W W' : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p) (get : W → P) (put : W → Q → W') :
    verifier (fun x => (s x).liftState get put) = verifier s := by
  simp only [verifier, toPublic_liftState]

/-! ### Verifier of an output-statement map -/

/-- The oracle verifier of `s.mapStmt f` decides as the oracle verifier of `s`, with an accepted
output statement mapped by `f`. -/
theorem oracleVerifier_mapStmt_decisionOn {In Out : OracleBundle}
    {StmtIn P Q StmtOut StmtOut' : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) (f : StmtOut → StmtOut')
    (stmt : StmtIn) (inData : In.Data) (tr : OracleTranscript p) :
    (oracleVerifier fun x => (s x).mapStmt f).decisionOn (stmt, inData) tr =
      ((oracleVerifier s).decisionOn (stmt, inData) tr).map fun r => (f r.1, r.2) := by
  rw [oracleVerifier_decisionOn_eq, oracleVerifier_decisionOn_eq, eval_mapStmt]
  split <;> rfl

/-- **The run of the verifier of an output-statement map.** Against every prover, the run of the
oracle verifier of `s.mapStmt f` is the run of the oracle verifier of `s` with an accepted output
statement mapped by `f`. Compare `OracleVerifier.run_mapOutput`, which maps the prover's output. -/
theorem oracleVerifier_mapStmt_run {ι : Type} {spec : OracleSpec.{0, 0} ι} {In Out : OracleBundle}
    {StmtIn P Q StmtOut StmtOut' : Type} {p : OracleProtocolSpec}
    {ProverOut : OracleTranscript p → Type}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) (f : StmtOut → StmtOut')
    (stmt : StmtIn) (inData : In.Data) (prover : OracleProverStrategy spec p ProverOut) :
    (oracleVerifier fun x => (s x).mapStmt f).run stmt inData prover =
      (fun obs => ⟨obs.1, obs.2.1, obs.2.2.map fun r => (f r.1, r.2)⟩) <$>
        (oracleVerifier s).run stmt inData prover := by
  rw [OracleVerifier.run_eq, OracleVerifier.run_eq, _root_.map_bind]
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, ⟨⟩⟩ := r
  rw [LawfulApplicative.map_pure]
  have h₁ := oracleVerifier_verifyWith_eq (fun x => (s x).mapStmt f) stmt inData tr
  have h₂ := oracleVerifier_verifyWith_eq s stmt inData tr
  simp only [eval_mapStmt] at h₁
  dsimp only
  rw [h₁.1, h₁.2, h₂.1, h₂.2]
  split <;> rfl

/-! ### Context lifts -/

/-- **The data of a context lift.** The inner script has input statement `InnerIn`, input oracles
`In'`, output statement `InnerOut`, and prover states `P` (at the start) and `Q` (at the end). It
runs in an outer context with input statement `OuterIn`, input oracles `In`, output statement
`OuterOut`, and prover states `W` and `W'`. The output oracles are the same in both contexts.

* `proj` computes the inner input statement from the outer one.
* `lift` computes the outer output statement from the outer input statement and the inner output
  statement.
* `oracles` answers the inner input oracles from the outer ones. It defaults to the identity
  when the two bundles are the same.
* `get` computes the inner prover state from the outer input statement and the outer state.
* `put` computes the outer final state from the outer input statement, the outer state at the
  start and the inner final state.

`ContextLift.toOracleStatementLens` and `ContextLift.toWitnessLens` read the lift as the lenses of
`ArkLib.Interactive.Oracle.LiftContext`. -/
structure ContextLift (OuterIn InnerIn OuterOut InnerOut : Type) (In In' : OracleBundle)
    (W P W' Q : Type) where
  /-- The inner input statement. -/
  proj : OuterIn → InnerIn
  /-- The outer output statement, from the outer input statement and the inner output
  statement. -/
  lift : OuterIn → InnerOut → OuterOut
  /-- The inner input oracles, answered from the outer ones. -/
  oracles : OuterIn → OracleMap In In' := by exact fun _ => OracleMap.id _
  /-- The inner prover state, from the outer input statement and the outer state. -/
  get : OuterIn → W → P
  /-- The outer final state, from the outer input statement, the outer state at the start and the
  inner final state. -/
  put : OuterIn → W → Q → W'

namespace ContextLift

variable {OuterIn InnerIn OuterOut InnerOut : Type} {In In' : OracleBundle} {W P W' Q : Type}

/-- The lift that changes only the prover's state. The statements and the oracles stay the same,
the inner state is `get w`, and the outer final state is `put w q`. -/
def ofState {S T : Type} {In : OracleBundle} (get : W → P) (put : W → Q → W') :
    ContextLift S S T T In In W P W' Q where
  proj x := x
  lift _ t := t
  get _ := get
  put _ := put

/-- The oracle statement lens of a lift, for the protocol `p` and the output oracles `Out`. It
projects the statement with `proj` and the input oracles with `oracles`, lifts the output
statement with `lift` and passes the inner output oracles on. -/
def toOracleStatementLens (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q)
    (p : OracleProtocolSpec) (Out : OracleBundle) :
    OracleStatementLens p OuterIn InnerIn OuterOut InnerOut In In' Out Out where
  stmt := ⟨L.proj, fun x _ t => L.lift x t⟩
  projOracle := L.oracles
  liftOracle _ _ := OracleMap.snd In Out

/-- The witness lens of a lift, for the protocol `p` and the output oracles `Out`. It projects the
prover's state with `get`. In the prover's output, it lifts the output statement with `lift` and
the final state with `put`, and keeps the output oracle data unchanged. -/
def toWitnessLens (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q)
    (p : OracleProtocolSpec) (Out : OracleBundle) :
    WitnessLens oracleRoles p (OuterIn × In.Data) W P
      (OracleVerifier.Output OuterOut Out × W') (OracleVerifier.Output InnerOut Out × Q) where
  proj x w := L.get x.1 w
  lift x w _ o := ((L.lift x.1 o.1.1, o.1.2), L.put x.1 w o.2)

/-- The statement lens on statements with oracle data projects the statement with `proj` and the
data with `oracles`. -/
@[simp]
theorem toOracleStatementLens_proj
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q) (p : OracleProtocolSpec)
    (Out : OracleBundle) (x : OuterIn × In.Data) :
    (L.toOracleStatementLens p Out).toStatementLens.proj x = (L.proj x.1, (L.oracles x.1).f x.2) :=
  rfl

/-- The statement lens on statements with oracle data lifts the output statement with `lift` and
keeps the output oracle data. -/
@[simp]
theorem toOracleStatementLens_lift
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q) (p : OracleProtocolSpec)
    (Out : OracleBundle) (x : OuterIn × In.Data) (path : Path p)
    (o : OracleVerifier.Output InnerOut Out) :
    (L.toOracleStatementLens p Out).toStatementLens.lift x path o = (L.lift x.1 o.1, o.2) :=
  rfl

end ContextLift

/-- **Lift a script family into a larger context.** On the outer input statement `x`, the lifted
script runs `s (L.proj x)`. `L.lift x` maps its output statement (`Choreo.mapStmt`), and
`L.oracles x` answers its input oracles (`Choreo.mapBundle`). `L.get x` and `L.put x` carry its
prover state through the run (`Choreo.liftState`). The protocol and the output oracles are those
of `s`. -/
def liftContext {m : Mode} {In In' Out : OracleBundle}
    {OuterIn InnerIn OuterOut InnerOut W P W' Q : Type} {p : m.Tree}
    (s : InnerIn → Choreo m (.base In') Out P Q InnerOut p)
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q) :
    OuterIn → Choreo m (.base In) Out W W' OuterOut p :=
  fun x => (((s (L.proj x)).mapStmt (L.lift x)).liftState (L.get x) (L.put x)).mapBundle
    (c' := .base In) (L.oracles x)

/-- `Choreo.liftContext` for an `OracleScript`, so that a `run` line can write
`run y ← (e).liftContext L`. -/
abbrev OracleScript.liftContext {In In' Out : OracleBundle}
    {OuterIn InnerIn OuterOut InnerOut W P W' Q : Type} {p : OracleProtocolSpec}
    (s : OracleScript InnerIn In' InnerOut Out p P Q)
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q) :
    OracleScript OuterIn In OuterOut Out p W W' :=
  Choreo.liftContext s L

/-- `Choreo.liftContext` for a `PlainScript`, so that a `run` line can write
`run y ← (e).liftContext L`. -/
abbrev PlainScript.liftContext {OuterIn InnerIn OuterOut InnerOut W P W' Q : Type}
    {p : ProtocolSpec} (s : PlainScript InnerIn InnerOut p P Q)
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut .empty .empty W P W' Q) :
    PlainScript OuterIn OuterOut p W W' :=
  Choreo.liftContext s L

section liftContext

variable {m : Mode} {In In' Out : OracleBundle} {OuterIn InnerIn OuterOut InnerOut W P W' Q : Type}

/-- `eval` of a lifted script is `eval` of the inner script on the projected statement and oracle
data, with the output statement lifted. -/
@[simp]
theorem eval_liftContext {p : m.Tree} (s : InnerIn → Choreo m (.base In') Out P Q InnerOut p)
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q) (x : OuterIn)
    (d : In.Data) (tr : Generic.Transcript m.roles p) :
    (liftContext s L x).eval d tr =
      (((s (L.proj x)).eval ((L.oracles x).f d) tr).1,
        L.lift x ((s (L.proj x)).eval ((L.oracles x).f d) tr).2.1,
        ((s (L.proj x)).eval ((L.oracles x).f d) tr).2.2) := by
  simp only [liftContext, eval_mapBundle, eval_liftState, eval_mapStmt]

/-- **Joint run of a lifted script.** The joint run of `liftContext s L` on the outer input is the
joint run of `s` on the projected statement, oracle data and prover state. In the result, `L.lift`
lifts the output statement in the prover's output and in the verdict, and `L.put` lifts the
prover's final state. -/
theorem jointRun_liftContext {p : m.Tree}
    (s : InnerIn → Choreo m (.base In') Out P Q InnerOut p)
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q) (x : OuterIn)
    (d : In.Data) (w : W) :
    jointRun (liftContext s L) x d w =
      (fun o => ⟨o.1, ((L.lift x o.2.1.1.1, o.2.1.1.2), L.put x w o.2.1.2),
        o.2.2.map fun r => (L.lift x r.1, r.2)⟩) <$>
        jointRun s (L.proj x) ((L.oracles x).f d) (L.get x w) := by
  simp only [jointRun, liftContext, jointRunAux_mapBundle, jointRunAux_liftState,
    jointRunAux_mapStmt, Functor.map_map]

/-- **The verifier bridge.** The oracle verifier of a lifted script family agrees with the oracle
verifier of `s` lifted along the oracle statement lens of `L`. -/
theorem oracleVerifier_liftContext_agrees {p : OracleProtocolSpec}
    (s : InnerIn → Choreo .oracle (.base In') Out P Q InnerOut p)
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q) :
    (oracleVerifier (liftContext s L)).Agrees
      ((oracleVerifier s).liftContext (L.toOracleStatementLens p Out)) := by
  refine OracleVerifier.Agrees.of_verifyWith (fun x d tr => ?_) (fun x d tr _ _ => ?_)
  · rw [OracleVerifier.liftContext_verifyWith, OracleStatementLens.inputRoute_f,
      (oracleVerifier_verifyWith_eq _ x d tr).1, eval_liftContext,
      (oracleVerifier_verifyWith_eq s _ _ tr).1]
    dsimp only [ContextLift.toOracleStatementLens]
    split <;> simp_all
  · rw [OracleVerifier.liftContext_outputMap_f, (oracleVerifier_verifyWith_eq _ x d tr).2,
      eval_liftContext]
    exact ((oracleVerifier_verifyWith_eq s _ _ tr).2).symm

/-- **The reduction bridge.** The run of the oracle reduction of a lifted script family is the run
of the lifted verifier against the lifted prover. The verifier is the oracle verifier of `s`,
lifted along the oracle statement lens of `L`. The prover is the honest prover of `s`, lifted along
the oracle statement lens and the witness lens of `L`. This is the form of
`OracleVerifier.liftContext_completeness`. -/
theorem oracleReduction_liftContext_runOutcome {p : OracleProtocolSpec}
    (s : InnerIn → Choreo .oracle (.base In') Out P Q InnerOut p)
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q) (x : OuterIn)
    (d : In.Data) (w : W) :
    (oracleReduction (liftContext s L)).runOutcome x d w =
      ((oracleVerifier s).liftContext (L.toOracleStatementLens p Out)).run x d
        (Generic.ProverStrategy.liftContext (L.toOracleStatementLens p Out).toStatementLens.proj
          (L.toWitnessLens p Out) (fun y v => oracleProver s y.1 y.2 v) (x, d) w) := by
  rw [oracleReduction_runOutcome_eq_jointRun, OracleVerifier.liftContext_run]
  unfold Generic.ProverStrategy.liftContext
  rw [OracleVerifier.run_mapOutput, Functor.map_map]
  change _ = _ <$> (oracleReduction s).runOutcome (L.proj x) ((L.oracles x).f d) (L.get x w)
  rw [oracleReduction_runOutcome_eq_jointRun, jointRun_liftContext]
  rfl

end liftContext

/-! ### Security of a lifted script -/

section security

variable {In In' Out : OracleBundle} {OuterIn InnerIn OuterOut InnerOut W P W' Q : Type}
  {p : OracleProtocolSpec}

/-- **Soundness of a lifted script.** Let the oracle verifier of `s` be sound with error `ε`. Let
the statement lens of `L` be sound for the outputs that the verifier of `s` can return. Then the
oracle verifier of the lifted script is sound with the same error. -/
theorem liftContext_nonAdaptiveSoundness
    (s : InnerIn → Choreo .oracle (.base In') Out P Q InnerOut p)
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles p))
    {outerLanguage : Set (OuterIn × In.Data)} {innerLanguage : Set (InnerIn × In'.Data)}
    {outerOutputLanguage : Set (OracleVerifier.Output OuterOut Out)}
    {innerOutputLanguage : Set (OracleVerifier.Output InnerOut Out)} {ε : ℝ≥0∞}
    (hlens : (L.toOracleStatementLens p Out).toStatementLens.IsSound outerLanguage innerLanguage
      outerOutputLanguage innerOutputLanguage (oracleVerifier s).Compatible)
    (h : (oracleVerifier s).nonAdaptiveSoundness oracle innerLanguage innerOutputLanguage ε) :
    (oracleVerifier (liftContext s L)).nonAdaptiveSoundness oracle outerLanguage
      outerOutputLanguage ε :=
  ((oracleVerifier_liftContext_agrees s L).oracleVerifier_nonAdaptiveSoundness_iff oracle _ _ ε).mpr
    (OracleVerifier.liftContext_nonAdaptiveSoundness _ _ oracle hlens h)

/-- **Round-by-round soundness of a lifted script.** Let the oracle verifier of `s` be
round-by-round sound with the draw `draw` and error `ε`. Let the statement lens of `L` be sound for
the outputs that the verifier of `s` can return. Then the oracle verifier of the lifted script is
round-by-round sound with the same draw and error. -/
theorem liftContext_rbrSoundnessUsing (s : InnerIn → Choreo .oracle (.base In') Out P Q InnerOut p)
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q)
    {outerLanguage : Set (OuterIn × In.Data)} {innerLanguage : Set (InnerIn × In'.Data)}
    {outerOutputLanguage : Set (OracleVerifier.Output OuterOut Out)}
    {innerOutputLanguage : Set (OracleVerifier.Output InnerOut Out)}
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞}
    (hlens : (L.toOracleStatementLens p Out).toStatementLens.IsSound outerLanguage innerLanguage
      outerOutputLanguage innerOutputLanguage (oracleVerifier s).Compatible)
    (h : (oracleVerifier s).rbrSoundnessUsing innerLanguage innerOutputLanguage draw ε) :
    (oracleVerifier (liftContext s L)).rbrSoundnessUsing outerLanguage outerOutputLanguage draw ε :=
  ((oracleVerifier_liftContext_agrees s L).rbrSoundnessUsing_iff _ _ draw ε).mpr
    (OracleVerifier.liftContext_rbrSoundnessUsing _ _ hlens h)

/-- **Round-by-round knowledge soundness of a lifted script.** Let the oracle verifier of `s` be
round-by-round knowledge sound with the draw `draw` and error `ε`. The extractor lens is built from
the statement lens of `L` and the witness maps `witOutProj` and `witInLift`. Let this lens be
knowledge sound for the outputs that the verifier of `s` can return. Then the oracle verifier of
the lifted script is round-by-round knowledge sound with the same draw and error.

The lens condition `lift_knowledgeSound` ranges over every terminal witness, including one that
fails the output relation. Consider a `witInLift` that copies a carried witness component from
the terminal witness into the extracted input witness. Given a valid inner input witness, it must
establish outer input validity for every terminal witness. This holds when input validity ignores
the component, or when inner validity implies the condition on it. Otherwise the carried
component needs a type that certifies its condition, or a reconstruction from the public input. -/
theorem liftContext_rbrKnowledgeSoundnessPrefixDraw
    {OuterWitIn : OuterIn × In.Data → Type} {InnerWitIn : InnerIn × In'.Data → Type}
    {OuterWitOut : OuterIn × In.Data → OracleTranscript p → Type}
    {InnerWitOut : InnerIn × In'.Data → OracleTranscript p → Type}
    (s : InnerIn → Choreo .oracle (.base In') Out P Q InnerOut p)
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q)
    [∀ stmt, Nonempty (InnerWitIn ((L.toOracleStatementLens p Out).toStatementLens.proj stmt))]
    (witOutProj : ∀ x tr, OuterWitOut x tr →
      InnerWitOut ((L.toOracleStatementLens p Out).toStatementLens.proj x) tr)
    (witInLift : ∀ x tr, OuterWitOut x tr →
      InnerWitIn ((L.toOracleStatementLens p Out).toStatementLens.proj x) → OuterWitIn x)
    {relInO : (stmt : OuterIn × In.Data) → OuterWitIn stmt → Prop}
    {relInI : (stmt : InnerIn × In'.Data) → InnerWitIn stmt → Prop}
    {relOutO : (stmt : OuterIn × In.Data) → (tr : OracleTranscript p) →
      OracleVerifier.Output OuterOut Out → OuterWitOut stmt tr → Prop}
    {relOutI : (stmt : InnerIn × In'.Data) → (tr : OracleTranscript p) →
      OracleVerifier.Output InnerOut Out → InnerWitOut stmt tr → Prop}
    {draw : PrefixDraw viewRoles ProbComp p} {ε : PrefixError oracleRoles p}
    (hlens : ((L.toOracleStatementLens p Out).toExtractorLens witOutProj witInLift).IsKnowledgeSound
      relInO relInI relOutO relOutI (oracleVerifier s).Compatible)
    (h : (oracleVerifier s).rbrKnowledgeSoundnessPrefixDraw relInI relOutI draw ε) :
    (oracleVerifier (liftContext s L)).rbrKnowledgeSoundnessPrefixDraw relInO relOutO draw ε :=
  ((oracleVerifier_liftContext_agrees s L).rbrKnowledgeSoundnessPrefixDraw_iff _ _ draw ε).mpr
    (OracleVerifier.liftContext_rbrKnowledgeSoundnessPrefixDraw _ witOutProj witInLift _ hlens h)

/-- **Completeness of a lifted script.** Let the oracle reduction of `s` be complete with error
`ε`. Let the context lens of `L` (its statement lens with its witness lens) be complete for the
outputs that the verifier of `s` can return. Then the oracle reduction of the lifted script is
complete with the same error. For perfect completeness, `PerfectlyComplete.liftContext` is an
alternative with direct conditions on the relations, which also holds in plain mode. Its output
condition quantifies over every related inner output, while `hlens` asks only about compatible
honest outcomes. -/
theorem liftContext_completeness (s : InnerIn → Choreo .oracle (.base In') Out P Q InnerOut p)
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles p))
    {relInO : Set ((OuterIn × In.Data) × W)} {relInI : Set ((InnerIn × In'.Data) × P)}
    {relOutO : Set (OracleVerifier.Output OuterOut Out × W')}
    {relOutI : Set (OracleVerifier.Output InnerOut Out × Q)} {ε : ℝ≥0∞}
    (hlens : ContextLens.IsComplete
      ⟨(L.toOracleStatementLens p Out).toStatementLens, L.toWitnessLens p Out⟩ relInO relInI
      ((OutputJudgement.ofPair (roles := oracleRoles) (protocol := p)).honest relOutO)
      ((OutputJudgement.ofPair (roles := oracleRoles) (protocol := p)).honest relOutI)
      (oracleVerifier s).Compatible)
    (h : (oracleReduction s).completeness oracle relInI relOutI ε) :
    (oracleReduction (liftContext s L)).completeness oracle relInO relOutO ε := by
  intro stmt w hrel
  dsimp only
  rw [oracleReduction_liftContext_runOutcome]
  exact OracleVerifier.liftContext_completeness _ _ _ (fun y v => oracleProver s y.1 y.2 v)
    oracle hlens h stmt w hrel

end security

/-! ### Perfect completeness of a lifted script -/

namespace PerfectlyComplete

variable {m : Mode} {In In' Out : OracleBundle} {StmtIn StmtOut : Type}
  {OuterIn InnerIn OuterOut InnerOut W P W' Q : Type}

/-- **Perfect completeness of a state lens.** Let `s` be perfectly complete from `relIn` to
`relOut`. Suppose every input `(stmt, w)` in `relIn'` gives an input `(stmt, get w)` in
`relIn`. Suppose also that, for every input `(stmt, w)` in `relIn'`, every output `(o, q)` in
`relOut` gives an output `(o, put w q)` in `relOut'`. Then the state lens of `s` is perfectly
complete from `relIn'` to `relOut'`. -/
theorem liftState {p : m.Tree} {s : StmtIn → Choreo m (.base In) Out P Q StmtOut p}
    {get : W → P} {put : W → Q → W'}
    {relIn : Set ((StmtIn × In.Data) × P)} {relOut : Set ((StmtOut × Out.Data) × Q)}
    {relIn' : Set ((StmtIn × In.Data) × W)} {relOut' : Set ((StmtOut × Out.Data) × W')}
    (h : PerfectlyComplete s relIn relOut)
    (hin : ∀ stmt w, (stmt, w) ∈ relIn' → (stmt, get w) ∈ relIn)
    (hout : ∀ stmt w o q, (stmt, w) ∈ relIn' → (o, q) ∈ relOut → (o, put w q) ∈ relOut') :
    PerfectlyComplete (fun x => (s x).liftState get put) relIn' relOut' := by
  intro stmt w hrel obs hobs
  simp only [jointRun, jointRunAux_liftState, _root_.support_map, Set.mem_image] at hobs
  obtain ⟨o, ho, rfl⟩ := hobs
  obtain ⟨hv, hout'⟩ := h stmt (get w) (hin stmt w hrel) o ho
  exact ⟨hv, hout stmt w _ _ hrel hout'⟩

/-- Perfect completeness of a state lens, for the relations that the lens induces. The induced
input relation contains the inputs whose projected state is an input of `s`. The induced output
relation contains the outputs whose state is `put w q` for some state `w` and some output `(o, q)`
of `s`. The output relation quantifies existentially over the
starting state `w`. It can therefore lose an invariant that depends on which starting input
produced the run. Constraints encoded in the output itself remain. A consumer that needs such an
invariant should use `PerfectlyComplete.liftState` with its own `relOut'`. -/
theorem liftState_induced {p : m.Tree} {s : StmtIn → Choreo m (.base In) Out P Q StmtOut p}
    {relIn : Set ((StmtIn × In.Data) × P)} {relOut : Set ((StmtOut × Out.Data) × Q)}
    (h : PerfectlyComplete s relIn relOut) (get : W → P) (put : W → Q → W') :
    PerfectlyComplete (fun x => (s x).liftState get put) {z | (z.1, get z.2) ∈ relIn}
      {r | ∃ w q, (r.1, q) ∈ relOut ∧ r.2 = put w q} :=
  h.liftState (fun _ _ hrel => hrel) fun _ w _ q _ hout => ⟨w, q, hout, rfl⟩

/-- **Perfect completeness of a lifted script.** Let `s` be perfectly complete from `relIn` to
`relOut`. Suppose every outer input in `relIn'` projects through `L` to an input in `relIn`.
Suppose also that every output of `s` in `relOut` lifts through `L` to an output in `relOut'`.
Then the lifted script is perfectly complete from `relIn'` to `relOut'`. This holds in both
modes.

The conditions are direct conditions on the relations. The output condition `hout` quantifies over
every related inner output, not only over the honest outcomes that `liftContext_completeness`
asks about through `ContextLens.IsComplete`. A script whose honest outputs are a strict part of
`relOut` can meet `ContextLens.IsComplete` and fail `hout`. -/
theorem liftContext {p : m.Tree} {s : InnerIn → Choreo m (.base In') Out P Q InnerOut p}
    {L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q}
    {relIn : Set ((InnerIn × In'.Data) × P)} {relOut : Set ((InnerOut × Out.Data) × Q)}
    {relIn' : Set ((OuterIn × In.Data) × W)} {relOut' : Set ((OuterOut × Out.Data) × W')}
    (h : PerfectlyComplete s relIn relOut)
    (hin : ∀ x d w, ((x, d), w) ∈ relIn' → ((L.proj x, (L.oracles x).f d), L.get x w) ∈ relIn)
    (hout : ∀ x d w o q, ((x, d), w) ∈ relIn' → (o, q) ∈ relOut →
      ((L.lift x o.1, o.2), L.put x w q) ∈ relOut') :
    PerfectlyComplete (Choreo.liftContext s L) relIn' relOut' := by
  intro stmt w hrel obs hobs
  rw [jointRun_liftContext, _root_.support_map] at hobs
  obtain ⟨o, ho, rfl⟩ := hobs
  obtain ⟨hv, hout'⟩ := h _ _ (hin stmt.1 stmt.2 w hrel) o ho
  refine ⟨?_, hout stmt.1 stmt.2 w _ _ hrel hout'⟩
  simp only [hv, Option.map_some]

/-- Perfect completeness of a lifted script, for the relations that the lift induces. The induced
input relation contains the outer inputs that project to inputs of `s`. The induced output
relation contains the outer outputs that lift an output of `s`. The output relation quantifies
existentially over the outer statement `x` and the starting state `w`. It can therefore lose an
invariant that depends on which starting input produced the run. An example is a carried witness
component equal to a public input value that the output does not record. Constraints encoded in
the output itself remain. A consumer that needs such an invariant should use
`PerfectlyComplete.liftContext` with its own `relOut'`. -/
theorem liftContext_induced {p : m.Tree} {s : InnerIn → Choreo m (.base In') Out P Q InnerOut p}
    {relIn : Set ((InnerIn × In'.Data) × P)} {relOut : Set ((InnerOut × Out.Data) × Q)}
    (h : PerfectlyComplete s relIn relOut)
    (L : ContextLift OuterIn InnerIn OuterOut InnerOut In In' W P W' Q) :
    PerfectlyComplete (Choreo.liftContext s L)
      {z | ((L.proj z.1.1, (L.oracles z.1.1).f z.1.2), L.get z.1.1 z.2) ∈ relIn}
      {r | ∃ x w o q, (o, q) ∈ relOut ∧ r = ((L.lift x o.1, o.2), L.put x w q)} :=
  h.liftContext (fun _ _ _ hrel => hrel) fun x _ w o q _ hout => ⟨x, w, o, q, hout, rfl⟩

end PerfectlyComplete

end Interactive.Choreo
