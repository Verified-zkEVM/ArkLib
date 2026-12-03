/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuxi Zheng, Chung Thai Nguyen, Michele Orrù
-/
module

public import ArkLib.Security.Game
public import ArkLib.Security.PrivateCoins
public import ArkLib.Relation.Prelude

/-!
# Non-interactive arguments

The honest prover generates an argument string from a statement and witness. The verifier
consumes the statement and argument string directly. Both algorithms share an oracle environment.

In the adaptive security games, the adversary chooses the statement and argument string. Public
oracle state is shared, and private samples are excluded from query budgets and extractor logs.
This module defines the failure events, the adversary, verifier and extractor types, the
experiments, and the security predicates. A NARG verifier is a plain function
`Statement → NARGString → OptionT (OracleComp oSpec) StmtOut`, so the module depends on no
protocol layer. A protocol layer reaches these predicates through an adapter. For the legacy
layer, `Verifier.toNARG` in `ArkLib.OracleReduction.NARG.Adapter` turns a one-message
`NonInteractiveVerifier` into a NARG verifier. `ArkLib.OracleReduction.InteractiveProof.Soundness`
proves each predicate equal to the adaptive interactive predicate at the one-message protocol
`⟨!v[.P_to_V], !v[Proof]⟩`. The games impose no
running-time bound.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
* [Chiesa, A. and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

open OracleComp OracleSpec
open scoped NNReal ProbabilityTheory

/-! ## Honest execution and completeness -/

section HonestArgument

/-- A non-interactive argument consists of NARG string generation and a decision algorithm.
No reduced statement or witness is computed or returned. -/
structure NonInteractiveArgument {ι : Type} (oSpec : OracleSpec ι)
    (Statement Witness NARGString : Type) where
  prover : Statement → Witness → OracleComp oSpec NARGString
  verifier : Statement → NARGString → OracleComp oSpec Bool

/-- An argument over shared oracles `oSpec` with a leading slot for private uniform draws. -/
abbrev NonInteractiveArgument.Randomized {ι : Type} (oSpec : OracleSpec ι)
    (Statement Witness NARGString : Type) :=
  NonInteractiveArgument (unifSpec + oSpec) Statement Witness NARGString

variable {ι : Type} {oSpec : OracleSpec ι} {Statement Witness NARGString : Type}

/-- Generate a NARG string and verify it in the same oracle world. -/
def NonInteractiveArgument.run
    (argument : NonInteractiveArgument oSpec Statement Witness NARGString)
    (stmt : Statement) (wit : Witness) : OracleComp oSpec Bool := do
  argument.verifier stmt (← argument.prover stmt wit)

/-- Completeness requires acceptance for every valid input, with the stated error bound. -/
def NonInteractiveArgument.completeness {σ : Type}
    (argument : NonInteractiveArgument oSpec Statement Witness NARGString)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (Statement × Witness)) (error : ℝ≥0) : Prop :=
  ∀ stmt wit, (stmt, wit) ∈ relation →
    Pr{let accepted ← (simulateQ impl (argument.run stmt wit)).run' (← init)}[
      accepted = true] ≥ 1 - error

/-- Argument completeness with uniform private draws and a handler for the shared oracles. -/
abbrev NonInteractiveArgument.Randomized.completeness {σ : Type}
    (argument : NonInteractiveArgument.Randomized oSpec Statement Witness NARGString)
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (relation : Set (Statement × Witness)) (error : ℝ≥0) : Prop :=
  NonInteractiveArgument.completeness argument init impl.withUniformCoins relation error

end HonestArgument

/-! ## Failure events and adversary types -/

/-- False-acceptance event on the NARG soundness experiment output
`Option (StmtIn × StmtOut)`: the prover output a false statement (`x ∉ langIn`) the verifier
accepted into `stmtOut ∈ langOut`. The unbounded and query-bounded predicates use the
same event. A statement-size bound `size x ≤ n` belongs in the event: take
`langIn := {x | size x ≤ n → x ∈ L}`, or let the verifier reject larger statements (for a legacy
Boolean verifier, `Verifier.restrictSize size n`). -/
def nargSoundFailEvent {StmtIn StmtOut : Type} (langIn : Set StmtIn) (langOut : Set StmtOut) :
    Option (StmtIn × StmtOut) → Prop
  | some (x, stmtOut) => x ∉ langIn ∧ stmtOut ∈ langOut
  | none => False

/-- Extraction-failure event on the NARG-KS experiment output
`StmtIn × Option WitIn × Option StmtOut`. The event holds when the verifier accepted into
`langOut` but the extractor returned no input witness or one outside `relIn`. The malicious NARG
prover supplies no output witness: [CO25, Definition 3.6] quantifies over the same adversaries as
[CO25, Definition 3.5], which output only a statement and a NARG string `(x, π)`. -/
def nargKSFailEvent {StmtIn WitIn StmtOut : Type}
    (relIn : Set (StmtIn × WitIn)) (langOut : Set StmtOut) :
    StmtIn × Option WitIn × Option StmtOut → Prop
  | (x, some witIn, some stmtOut) => stmtOut ∈ langOut ∧ (x, witIn) ∉ relIn
  | (_, none, some stmtOut) => stmtOut ∈ langOut
  | _ => False

/-- NARG extraction fails when every returned witness is invalid and the verifier accepted. -/
theorem nargKSFailEvent_iff {X W Y : Type} (r : Set (X × W)) (s : Set Y)
    (x : X) (w : Option W) (y : Option Y) :
    nargKSFailEvent r s (x, w, y) ↔ (∀ v ∈ w, (x, v) ∉ r) ∧ ∃ v ∈ y, v ∈ s := by
  cases w <;> cases y <;> simp [nargKSFailEvent, and_comm]

namespace NARG

/-- A malicious NARG prover chooses a statement and NARG string and has private coins. -/
abbrev Prover {ι : Type} (publicSpec : OracleSpec ι) (Statement NARGString : Type) :=
  OracleComp (unifSpec + publicSpec) (Statement × NARGString)

/-- A NARG verifier reads a statement and a NARG string, queries the public oracles, and either
rejects (`none`) or accepts into an output statement. A Boolean decision is the case
`StmtOut = Unit` (see `NARG.Verifier.ofBool`). -/
abbrev Verifier {ι : Type} (publicSpec : OracleSpec ι) (Statement NARGString StmtOut : Type) :=
  Statement → NARGString → OptionT (OracleComp publicSpec) StmtOut

/-- A straight-line NARG extractor receives the statement, the NARG string, and both public
query logs. It runs in the final shared oracle state: its public queries go to the game's oracle
handler and its private coins are uniform. No running-time bound is imposed. The inputs are those
of [ChiesaYogev2024, Definition 7.1.5].

The interface is more permissive than both sources in three ways.
* It may draw private coins. [ChiesaYogev2024, Definition 7.1.5] allows a probabilistic
  extractor. [CO25, Definition 3.6] asks for a deterministic one, but the paper's use of it needs
  randomness, so ArkLib keeps the randomized form.
* It may query the public oracles, which neither source allows.
* It receives the verifier log, which CO25 withholds.

A source's extractor is the specialization that reads only the inputs the source prescribes, makes
no public-oracle queries, and satisfies the source's time bound. For CO25 it is also
deterministic. A theorem that claims a source's notion must exhibit an extractor of that form. -/
abbrev Extractor {ι : Type} (publicSpec : OracleSpec ι) (Statement Witness NARGString : Type) :=
  Statement → NARGString → QueryLog publicSpec → QueryLog publicSpec →
    OptionT (OracleComp (unifSpec + publicSpec)) Witness

namespace Verifier

variable {ι : Type} {oSpec : OracleSpec ι} {Statement NARGString StmtOut : Type}

/-- Accept with the unit output when a Boolean decision returns `true`, and reject otherwise. -/
def ofBool (decide : Statement → NARGString → OracleComp oSpec Bool) :
    Verifier oSpec Statement NARGString Unit :=
  fun x π => do if ← OptionT.lift (decide x π) then pure () else failure

/-- Run a NARG verifier and record its public queries, including on rejection. -/
abbrev runWithLog (verifier : Verifier oSpec Statement NARGString StmtOut)
    (x : Statement) (π : NARGString) : OracleComp oSpec (Option StmtOut × QueryLog oSpec) :=
  withQueryLog (verifier x π).run

end Verifier

end NARG

/-! ## Adaptive NARG experiments

Each notion has one experiment. The prover chooses a statement and NARG string, using public
oracles and private randomness, and the verifier makes only public queries.

The KS extractor is straight-line: it receives the statement, NARG string, and both
public-query logs, but no prover handle. It queries the public oracles through the game's
handler, in the state left by verification, and samples private coins through `unifSpec`,
which the game answers uniformly. No running-time bound is imposed here.
-/
section AdaptiveNARG

variable {ι : Type} {oSpec : OracleSpec ι} {σ StmtIn Proof StmtOut WitIn : Type}

/-- **[CO25, Definition 3.5]** Run the adaptive prover and verifier in one public-oracle state.
The prover's private coins are uniform `unifSpec` queries; the verifier makes only public queries.
An absent verifier output produces `none`. -/
def adaptiveNARGSoundnessExp
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (verifier : NARG.Verifier oSpec StmtIn Proof StmtOut)
    (P : NARG.Prover oSpec StmtIn Proof) :
    ProbComp (Option (StmtIn × StmtOut)) :=
  AdaptiveGame.run init ((QueryImpl.id' unifSpec).addLift impl) P
    (fun a => liftComp (verifier a.1 a.2).run _)
    (fun a out => out.map (a.1, ·))

/-- The adaptive NARG soundness experiment in its optional-computation form. -/
theorem adaptiveNARGSoundnessExp_eq_option
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (verifier : NARG.Verifier oSpec StmtIn Proof StmtOut)
    (P : NARG.Prover oSpec StmtIn Proof) :
    adaptiveNARGSoundnessExp init impl verifier P = (do
  (simulateQ ((QueryImpl.id' unifSpec).addLift impl : QueryImpl _ (StateT σ ProbComp)) (do
    let ⟨x, π⟩ ← P
    let stmtOut ← OptionT.mk (liftComp (verifier x π).run (unifSpec + oSpec))
    return (x, stmtOut) : OptionT (OracleComp (unifSpec + oSpec))
      (StmtIn × StmtOut))).run' (← init)) := by
  exact AdaptiveGame.run_eq_runOption init ((QueryImpl.id' unifSpec).addLift impl) P
    (fun a => OptionT.mk (liftComp (verifier a.1 a.2).run (unifSpec + oSpec)))
    (fun a out => (a.1, out))

/-- **[CO25, Definition 3.6, adapted]** Run the prover, verifier, and straight-line extractor.
The extractor receives separate public-query logs; private prover samples are excluded.
It queries the public oracles through `impl` in the state left by verification, and its private
coins are uniform. It does not receive the prover or its private samples. Extractor failure is
retained as `none`. -/
def adaptiveNARGKnowledgeSoundnessExp
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (verifier : NARG.Verifier oSpec StmtIn Proof StmtOut)
    (extractor : NARG.Extractor oSpec StmtIn WitIn Proof)
    (P : NARG.Prover oSpec StmtIn Proof) :
    ProbComp (StmtIn × Option WitIn × Option StmtOut) :=
  AdaptiveGame.runWithExtractor init ((QueryImpl.id' unifSpec).addLift impl)
    ((QueryImpl.id' unifSpec).addLift impl)
    P.withQueryLog
    (fun a => liftComp (verifier.runWithLog a.1.1 a.1.2) _)
    (fun a v => extractor a.1.1 a.1.2 a.2.publicQueries v.2)
    (fun a v wit => (a.1.1, wit, v.1))

/-- The adaptive NARG knowledge experiment in its logged prover/verifier form. -/
theorem adaptiveNARGKnowledgeSoundnessExp_eq
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (verifier : NARG.Verifier oSpec StmtIn Proof StmtOut)
    (extractor : NARG.Extractor oSpec StmtIn WitIn Proof)
    (P : NARG.Prover oSpec StmtIn Proof) :
    adaptiveNARGKnowledgeSoundnessExp init impl verifier extractor P = (do
  StateT.run' (do
    let ⟨x, π, proverLog, stmtOut, trV⟩ ←
      simulateQ ((QueryImpl.id' unifSpec).addLift impl) (do
        let ⟨⟨x, π⟩, proverLog⟩ ← P.withQueryLog
        let ⟨stmtOut, trV⟩ ← liftComp (verifier.runWithLog x π) _
        return (x, π, proverLog, stmtOut, trV))
    let trP := proverLog.publicQueries
    let witIn ← simulateQ ((QueryImpl.id' unifSpec).addLift impl) (extractor x π trP trV).run
    return (x, witIn, stmtOut)) (← init)) := by
  simp only [adaptiveNARGKnowledgeSoundnessExp, AdaptiveGame.runWithExtractor,
    AdaptiveGame.execute, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc]

end AdaptiveNARG

/-! ## NARG security

Adaptive NARG soundness and knowledge soundness are stated in the form of [CO25, Definitions 3.5
and 3.6]: the adversary outputs a statement and a NARG string `(x, π)`, and the bound is on
`adaptiveNARGSoundnessExp` or `adaptiveNARGKnowledgeSoundnessExp`.

There are no separate definitions for families over a security parameter `λ` and an instance
bound `n`. A theorem quantifies over `λ`, `n`, and the query budget itself, and a statement-size
bound belongs in the failure event (see `nargSoundFailEvent`). -/

namespace NARG.Verifier

variable {ι σ Stmt Proof Out Wit : Type} {oSpec : OracleSpec ι}
  (V : NARG.Verifier oSpec Stmt Proof Out)
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- **[CO25, Definition 3.5, adapted]** Adaptive NARG soundness without a query budget: for every
adversary with private coins that outputs a statement and a NARG string, the verifier accepts a
false statement with probability at most `error`. -/
def adaptiveNARGSoundness (langIn : Set Stmt) (langOut : Set Out) (error : ENNReal) : Prop :=
  ∀ P : NARG.Prover oSpec Stmt Proof,
    Pr{let out ← adaptiveNARGSoundnessExp init impl V P}[
      nargSoundFailEvent langIn langOut out] ≤ error

/-- **[CO25, Definition 3.5]** Adaptive NARG soundness for a public-query selector and budget:
for every adversary that makes at most `t` selected queries and outputs a statement and a NARG
string, the verifier accepts a false statement with probability at most `error`. The budget
excludes private draws; it does not truncate the experiment. -/
def adaptiveNARGSoundnessQueryBounded (langIn : Set Stmt) (langOut : Set Out)
    (counts : ι → Prop) [DecidablePred counts] (t : ℕ) (error : ENNReal) : Prop :=
  ∀ P : NARG.Prover oSpec Stmt Proof, P.IsQueryBoundP (publicQuerySelector counts) t →
    Pr{let out ← adaptiveNARGSoundnessExp init impl V P}[
      nargSoundFailEvent langIn langOut out] ≤ error

/-- **[ChiesaYogev2024, Definition 7.1.5; CO25, Definition 3.6, adapted]** Adaptive NARG knowledge
soundness for a named straight-line extractor, without a query budget. For every adversary, the
probability that the verifier accepts and the extractor fails is at most `error`. The extractor
runs after the verifier in the same public-oracle state. It receives both public logs, which
exclude private draws. -/
def adaptiveNARGKnowledgeSoundnessWithExtractor
    (relIn : Set (Stmt × Wit)) (langOut : Set Out) (E : NARG.Extractor oSpec Stmt Wit Proof)
    (error : ENNReal) : Prop :=
  ∀ P : NARG.Prover oSpec Stmt Proof,
    Pr{let out ← adaptiveNARGKnowledgeSoundnessExp init impl V E P}[
      nargKSFailEvent relIn langOut out] ≤ error

/-- **[ChiesaYogev2024, Definition 7.1.5; CO25, Definition 3.6, adapted]** Adaptive NARG knowledge
soundness for a named straight-line extractor and a public-query budget. The budget restricts the
adversary, not the extractor. -/
def adaptiveNARGKnowledgeSoundnessQueryBoundedWithExtractor
    (relIn : Set (Stmt × Wit)) (langOut : Set Out) (E : NARG.Extractor oSpec Stmt Wit Proof)
    (counts : ι → Prop) [DecidablePred counts] (t : ℕ) (error : ENNReal) : Prop :=
  ∀ P : NARG.Prover oSpec Stmt Proof, P.IsQueryBoundP (publicQuerySelector counts) t →
    Pr{let out ← adaptiveNARGKnowledgeSoundnessExp init impl V E P}[
      nargKSFailEvent relIn langOut out] ≤ error

/-- Adaptive knowledge soundness with one extractor for all provers.
The existential quantifier imposes no computability or resource bound. A classical witness
selector can ignore the logs and return a witness for any true statement. See
`NARG.Verifier.adaptiveNARGKnowledgeSoundness_iff_adaptiveNARGSoundness` for this equivalence. -/
def adaptiveNARGKnowledgeSoundness
    (relIn : Set (Stmt × Wit)) (langOut : Set Out) (error : ENNReal) : Prop :=
  ∃ E, V.adaptiveNARGKnowledgeSoundnessWithExtractor init impl relIn langOut E error

/-- One straight-line extractor for all public-query budgets. The extractor is chosen before
both the budget and the prover. As in `adaptiveNARGKnowledgeSoundness`, the existential
extractor can select a witness by classical choice. See
`NARG.Verifier.adaptiveNARGKnowledgeSoundnessQueryBounded_iff_adaptiveNARGSoundnessQueryBounded`
for the collapse to query-bounded soundness. -/
def adaptiveNARGKnowledgeSoundnessQueryBounded
    (relIn : Set (Stmt × Wit)) (langOut : Set Out)
    (counts : ι → Prop) [DecidablePred counts] (error : ℕ → ENNReal) : Prop :=
  ∃ E, ∀ t, V.adaptiveNARGKnowledgeSoundnessQueryBoundedWithExtractor init impl
    relIn langOut E counts t (error t)

private theorem fst_map_withQueryLog {α : Type} {spec : OracleSpec ι}
    (p : OracleComp spec α) : Prod.fst <$> p.withQueryLog = p :=
  loggingOracle.fst_map_run_simulateQ p

/-- Discarding extraction and query logs preserves NARG false acceptance. -/
theorem adaptiveNARGKnowledgeSoundnessExp_prEvent
    (E : NARG.Extractor oSpec Stmt Wit Proof) (P : NARG.Prover oSpec Stmt Proof)
    (bad : Stmt × Option Wit × Option Out → Prop)
    (base : Option (Stmt × Out) → Prop)
    (h : ∀ x w y, bad (x, w, y) ↔ base (y.map (x, ·))) :
    Pr{let a ← adaptiveNARGKnowledgeSoundnessExp init impl V E P}[bad a] =
      Pr{let a ← adaptiveNARGSoundnessExp init impl V P}[base a] := by
  rw [adaptiveNARGKnowledgeSoundnessExp,
    AdaptiveGame.prEvent_runWithExtractor_eq init _ _ P.withQueryLog _ _ _ bad
      (fun a v => base (v.1.map (a.1.1, ·))) (fun a v w => h _ _ _)]
  have erase : (do
      let a ← P.withQueryLog
      let v ← liftComp (V.runWithLog a.1.1 a.1.2) (unifSpec + oSpec)
      pure (base (v.1.map (a.1.1, ·)))) = (do
      let a ← P
      let v ← liftComp (V a.1 a.2).run (unifSpec + oSpec)
      pure (base (v.map (a.1, ·)))) := by
    rw [← bind_map_left Prod.fst P.withQueryLog (fun a : Stmt × Proof => do
      let v ← liftComp (V.runWithLog a.1 a.2) (unifSpec + oSpec)
      pure (base (v.1.map (a.1, ·)))), fst_map_withQueryLog]
    apply bind_congr
    rintro ⟨x, proof⟩
    rw [← bind_map_left Prod.fst (liftComp (V.runWithLog x proof) (unifSpec + oSpec))
      (fun v => pure (base (v.map (x, ·))))]
    simp only [← liftComp_map, runWithLog, fst_map_withQueryLog]
  simp only [adaptiveNARGSoundnessExp, AdaptiveGame.run]
  rw [erase]
  simp only [StateT.run'_eq, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, map_bind, map_pure]

private theorem adaptiveNARGKnowledgeSoundness_admissible_iff {T : Type}
    (relIn : Set (Stmt × Wit)) (langOut : Set Out)
    (admissible : T → NARG.Prover oSpec Stmt Proof → Prop) (error : T → ENNReal) :
    (∃ E, ∀ t P, admissible t P → Pr{let a ← (adaptiveNARGKnowledgeSoundnessExp
      init impl V E P)}[nargKSFailEvent relIn langOut a] ≤ error t) ↔
    ∀ t P, admissible t P → Pr{let a ← adaptiveNARGSoundnessExp init impl V P}[
      nargSoundFailEvent relIn.language langOut a] ≤ error t := by
  have marginal (E : NARG.Extractor oSpec Stmt Wit Proof) P :=
    V.adaptiveNARGKnowledgeSoundnessExp_prEvent init impl E P
    (fun a => nargSoundFailEvent relIn.language langOut (a.2.2.map (a.1, ·)))
    (nargSoundFailEvent relIn.language langOut) (fun _ _ _ => Iff.rfl)
  constructor
  · rintro ⟨E, hE⟩ t P hP
    rw [← marginal E P]
    refine (prEvent_mono _ _ _ ?_).trans (hE t P hP)
    rintro ⟨x, w, _ | y⟩ h
    · exact False.elim h
    · exact (nargKSFailEvent_iff _ _ _ _ _).2
        ⟨fun v _ => (Set.not_mem_language_iff _ _).1 h.1 v, y, rfl, h.2⟩
  · intro h
    let E : NARG.Extractor oSpec Stmt Wit Proof := fun x _ _ _ =>
      OptionT.mk (pure (relIn.chooseWitness x))
    refine ⟨E, fun t P hP => ?_⟩
    have hc (x : Stmt) (y : Option Out) : nargKSFailEvent relIn langOut
        (x, relIn.chooseWitness x, y) ↔
        nargSoundFailEvent relIn.language langOut (y.map (x, ·)) := by
      rw [nargKSFailEvent_iff, Set.forall_mem_chooseWitness_notMem_iff]
      cases y <;> simp [nargSoundFailEvent]
    have he := marginal E P
    have he' : Pr{let a ← adaptiveNARGKnowledgeSoundnessExp init impl V E P}[
        nargKSFailEvent relIn langOut a] = Pr{let a ← adaptiveNARGSoundnessExp init impl V P}[
        nargSoundFailEvent relIn.language langOut a] := by
      rw [← he]
      simp only [adaptiveNARGKnowledgeSoundnessExp, AdaptiveGame.runWithExtractor,
        AdaptiveGame.execute, E, OptionT.run_mk, simulateQ_pure, simulateQ_bind,
        StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind, map_pure,
        bind_assoc, pure_bind, hc]
    exact he'.le.trans (h t P hP)

/-- Unrestricted existential NARG extraction is equivalent to soundness for the input language. -/
theorem adaptiveNARGKnowledgeSoundness_iff_adaptiveNARGSoundness
    (relIn : Set (Stmt × Wit)) (langOut : Set Out) (error : ENNReal) :
    V.adaptiveNARGKnowledgeSoundness init impl relIn langOut error ↔
      V.adaptiveNARGSoundness init impl relIn.language langOut error := by
  simpa only [adaptiveNARGKnowledgeSoundness, adaptiveNARGKnowledgeSoundnessWithExtractor,
    adaptiveNARGSoundness, forall_const, true_implies] using
    V.adaptiveNARGKnowledgeSoundness_admissible_iff init impl (T := Unit)
      relIn langOut (fun _ _ => True) (fun _ => error)

/-- One unrestricted extractor works for every query budget exactly when NARG soundness does. -/
theorem adaptiveNARGKnowledgeSoundnessQueryBounded_iff_adaptiveNARGSoundnessQueryBounded
    (relIn : Set (Stmt × Wit)) (langOut : Set Out)
    (counts : ι → Prop) [DecidablePred counts] (error : ℕ → ENNReal) :
    V.adaptiveNARGKnowledgeSoundnessQueryBounded init impl relIn langOut counts error ↔
      ∀ t, V.adaptiveNARGSoundnessQueryBounded init impl
        relIn.language langOut counts t (error t) :=
  V.adaptiveNARGKnowledgeSoundness_admissible_iff init impl relIn langOut
    (fun t P => P.IsQueryBoundP (publicQuerySelector counts) t) error

/-- With no output statement, the verifier never accepts, so false acceptance has
probability zero. -/
theorem prEvent_nargSoundFailEvent_of_isEmpty [IsEmpty Out]
    (langIn : Set Stmt) (langOut : Set Out) (P : NARG.Prover oSpec Stmt Proof) :
    Pr{let out ← adaptiveNARGSoundnessExp init impl V P}[
      nargSoundFailEvent langIn langOut out] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ <| by
    rintro (_ | ⟨_, y⟩) _ h
    · exact h
    · exact isEmptyElim y

/-- With no output statement, the verifier never accepts, so extraction failure has
probability zero. -/
theorem prEvent_nargKSFailEvent_of_isEmpty [IsEmpty Out]
    (relIn : Set (Stmt × Wit)) (langOut : Set Out) (E : NARG.Extractor oSpec Stmt Wit Proof)
    (P : NARG.Prover oSpec Stmt Proof) :
    Pr{let out ← adaptiveNARGKnowledgeSoundnessExp init impl V E P}[
      nargKSFailEvent relIn langOut out] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ <| by
    rintro ⟨_, w, _ | y⟩ _ h
    · cases w <;> exact h
    · exact isEmptyElim y

end NARG.Verifier

/-! ## Private coins and public logs

A prover that samples from its own private oracle is a uniform-coin prover after its sampler is
compiled into `unifSpec` queries (`normalizePrivateCoins`). The experiments below are unchanged by
this compilation, and the extractor receives the same public log. An extractor that makes no
public queries runs after the public-oracle state is discarded.
-/
section PrivateCoins

variable {ι : Type} {oSpec : OracleSpec ι} {σ StmtIn Proof StmtOut WitIn : Type}

/-- Execute the prover with uniform private coins, then verify using only public queries. -/
theorem adaptiveNARGSoundnessExp_eq
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (verifier : NARG.Verifier oSpec StmtIn Proof StmtOut)
    (P : NARG.Prover oSpec StmtIn Proof) :
    adaptiveNARGSoundnessExp init impl verifier P = (do
      (do
        let ⟨x, π⟩ ← simulateQ
          ((QueryImpl.id' unifSpec).addLift impl : QueryImpl _ (StateT σ ProbComp)) P
        let output ← simulateQ impl (verifier x π).run
        return output.map (x, ·)).run' (← init)) := by
  simp only [adaptiveNARGSoundnessExp, AdaptiveGame.run, simulateQ_bind, simulateQ_pure,
    QueryImpl.addLift_def, QueryImpl.liftTarget_self, QueryImpl.simulateQ_add_liftComp_right]

/-- A prover with a custom private sampler is a uniform-coin prover: compiling the sampler
gives the soundness experiment in which the original prover samples with `sampler`. -/
theorem adaptiveNARGSoundnessExp_normalizePrivateCoins
    {κ : Type} {privateSpec : OracleSpec κ}
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (sampler : QueryImpl privateSpec ProbComp)
    (verifier : NARG.Verifier oSpec StmtIn Proof StmtOut)
    (P : OracleComp (privateSpec + oSpec) (StmtIn × Proof)) :
    adaptiveNARGSoundnessExp init impl verifier (normalizePrivateCoins sampler P) = (do
      (do
        let ⟨x, π⟩ ← simulateQ (sampler.addLift impl : QueryImpl _ (StateT σ ProbComp)) P
        let output ← simulateQ impl (verifier x π).run
        return output.map (x, ·)).run' (← init)) := by
  rw [adaptiveNARGSoundnessExp_eq, simulateQ_normalizePrivateCoins]

private theorem adaptiveNARGKnowledgeSoundnessExp_publicLog
    {κ : Type} {spec : OracleSpec κ}
    (init : ProbComp σ) (H : QueryImpl (spec + oSpec) (StateT σ ProbComp))
    (extractorImpl : QueryImpl (unifSpec + oSpec) (StateT σ ProbComp))
    (verifier : NARG.Verifier oSpec StmtIn Proof StmtOut)
    (extractor : NARG.Extractor oSpec StmtIn WitIn Proof)
    (Q : OracleComp (spec + oSpec) (StmtIn × Proof)) :
    AdaptiveGame.runWithExtractor init H extractorImpl Q.withQueryLog
      (fun a => liftComp (verifier.runWithLog a.1.1 a.1.2) _)
      (fun a v => extractor a.1.1 a.1.2 a.2.publicQueries v.2)
      (fun a v wit => (a.1.1, wit, v.1)) =
    AdaptiveGame.runWithExtractor init H extractorImpl
      ((fun r => (r.1, r.2.publicQueries)) <$> Q.withQueryLog)
      (fun a => liftComp (verifier.runWithLog a.1.1 a.1.2) _)
      (fun a v => extractor a.1.1 a.1.2 a.2 v.2)
      (fun a v wit => (a.1.1, wit, v.1)) := by
  simp only [AdaptiveGame.runWithExtractor, AdaptiveGame.execute, simulateQ_bind, simulateQ_pure,
    bind_assoc, pure_bind, bind_map_left]

/-- A prover with a custom private sampler is a uniform-coin prover for knowledge soundness:
compiling the sampler gives the extraction experiment in which the original prover samples with
`sampler`. The extractor receives the same public query log. -/
theorem adaptiveNARGKnowledgeSoundnessExp_normalizePrivateCoins
    {κ : Type} {privateSpec : OracleSpec κ}
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (sampler : QueryImpl privateSpec ProbComp)
    (verifier : NARG.Verifier oSpec StmtIn Proof StmtOut)
    (extractor : NARG.Extractor oSpec StmtIn WitIn Proof)
    (P : OracleComp (privateSpec + oSpec) (StmtIn × Proof)) :
    adaptiveNARGKnowledgeSoundnessExp init impl verifier extractor
        (normalizePrivateCoins sampler P) =
      AdaptiveGame.runWithExtractor init (sampler.addLift impl)
        ((QueryImpl.id' unifSpec).addLift impl) P.withQueryLog
        (fun a => liftComp (verifier.runWithLog a.1.1 a.1.2) _)
        (fun a v => extractor a.1.1 a.1.2 a.2.publicQueries v.2)
        (fun a v wit => (a.1.1, wit, v.1)) := by
  rw [adaptiveNARGKnowledgeSoundnessExp, adaptiveNARGKnowledgeSoundnessExp_publicLog,
    adaptiveNARGKnowledgeSoundnessExp_publicLog, publicQueries_withQueryLog_normalizePrivateCoins]
  simp only [AdaptiveGame.runWithExtractor, AdaptiveGame.execute, simulateQ_bind,
    simulateQ_pure]
  simp only [simulateQ_normalizePrivateCoins]
  simp only [QueryImpl.addLift_def, QueryImpl.liftTarget_self,
    QueryImpl.simulateQ_add_liftComp_right]

/-- Lift a NARG extractor that makes no public queries to one that may make them. -/
def liftNARGExtractor
    (extractor : StmtIn → Proof → QueryLog oSpec → QueryLog oSpec → OptionT ProbComp WitIn) :
    NARG.Extractor oSpec StmtIn WitIn Proof :=
  fun x π logP logV => OptionT.mk (liftComp (extractor x π logP logV).run (unifSpec + oSpec))

/-- An extractor without public queries can run after the public-oracle state is discarded. -/
theorem adaptiveNARGKnowledgeSoundnessExp_liftNARGExtractor
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (verifier : NARG.Verifier oSpec StmtIn Proof StmtOut)
    (extractor : StmtIn → Proof → QueryLog oSpec → QueryLog oSpec → OptionT ProbComp WitIn)
    (P : NARG.Prover oSpec StmtIn Proof) :
    adaptiveNARGKnowledgeSoundnessExp init impl verifier (liftNARGExtractor extractor) P = (do
      let ⟨x, π, tr, stmtOut, trV⟩ ←
        (simulateQ ((QueryImpl.id' unifSpec).addLift impl :
            QueryImpl _ (StateT σ ProbComp)) (do
          let ⟨⟨x, π⟩, tr⟩ ← P.withQueryLog
          let ⟨stmtOut, trV⟩ ← liftComp (verifier.runWithLog x π) _
          return (x, π, tr, stmtOut, trV))).run' (← init)
      let witIn ← (extractor x π tr.publicQueries trV).run
      return (x, witIn, stmtOut)) := by
  have hE (x : StmtIn) (π : Proof) (logP logV : QueryLog oSpec) :
      simulateQ ((QueryImpl.id' unifSpec).addLift impl : QueryImpl _ (StateT σ ProbComp))
        (liftNARGExtractor extractor x π logP logV).run =
        liftM (extractor x π logP logV).run := by
    simp only [liftNARGExtractor, OptionT.run_mk, QueryImpl.addLift_def,
      QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget, simulateQ_id']
  simp only [adaptiveNARGKnowledgeSoundnessExp_eq, hE, StateT.run'_bind', StateT.run'_pure']
  simp [StateT.run'_eq, bind_map_left, map_bind]

/-- Embedding a prover without private queries preserves the soundness experiment. -/
theorem adaptiveNARGSoundnessExp_liftComp
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (verifier : NARG.Verifier oSpec StmtIn Proof StmtOut)
    (P : OracleComp oSpec (StmtIn × Proof)) :
    adaptiveNARGSoundnessExp init impl verifier
      (liftCompRight P) = (do
      (simulateQ impl (do
        let ⟨x, π⟩ ← P
        let stmtOut ← verifier x π
        return (x, stmtOut) : OptionT (OracleComp oSpec) (StmtIn × StmtOut))).run' (← init)) := by
  rw [adaptiveNARGSoundnessExp_eq]
  simp only [liftCompRight]
  change _ = (do
    (simulateQ impl (do
      let ⟨x, π⟩ ← P
      let stmtOut ← verifier x π
      return (x, stmtOut) : OptionT (OracleComp oSpec) (StmtIn × StmtOut)).run).run' (← init))
  simp only [QueryImpl.addLift_def, QueryImpl.liftTarget_self,
    QueryImpl.simulateQ_add_liftComp_right, StateT.run'_bind', StateT.run'_pure',
    OptionT.liftM_def, OptionT.run_bind, Option.elimM, OptionT.run_lift, OptionT.run_pure,
    bind_assoc, pure_bind, Option.elim_some, simulateQ_bind]
  apply bind_congr
  intro state
  apply bind_congr
  intro proverResult
  apply bind_congr
  intro verifierResult
  cases verifierResult.1 <;> simp

/-- Embedding a prover without private queries preserves its public log and KS experiment. -/
theorem adaptiveNARGKnowledgeSoundnessExp_liftComp
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (verifier : NARG.Verifier oSpec StmtIn Proof StmtOut)
    (extractor : StmtIn → Proof → QueryLog oSpec → QueryLog oSpec → OptionT ProbComp WitIn)
    (P : OracleComp oSpec (StmtIn × Proof)) :
    adaptiveNARGKnowledgeSoundnessExp init impl verifier (liftNARGExtractor extractor)
      (liftCompRight P) = (do
      let ⟨x, π, tr, stmtOut, trV⟩ ←
        (simulateQ impl (do
          let ⟨⟨x, π⟩, tr⟩ ← P.withQueryLog
          let ⟨stmtOut, trV⟩ ← verifier.runWithLog x π
          return (x, π, tr, stmtOut, trV))).run' (← init)
      let witIn ← (extractor x π tr trV).run
      return (x, witIn, stmtOut)) := by
  rw [adaptiveNARGKnowledgeSoundnessExp_liftNARGExtractor]
  unfold liftCompRight
  rw [withQueryLog_liftComp_right]
  simp only [
    bind_map_left, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure,
    QueryImpl.addLift_def, QueryImpl.simulateQ_add_liftComp_right,
    StateT.run'_bind', StateT.run'_pure']
  simp [QueryLog.publicQueries, QueryLog.snd, QueryLog.inr]

end PrivateCoins
