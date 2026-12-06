/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition.Reduction
public import ArkLib.Interactive.Security.Completeness
public import ArkLib.Interactive.Security.Composition.Experiment
public import ArkLib.ToMathlib.Data.ENNReal.Operations

/-!
# Completeness of appended reductions

The experiment reserves the first slot for coins, then uses the world and challenge slots.
The verifier's embedding sends its queries to the world.

This file proves that an appended reduction `R₁.append R₂` is complete with error `ε₁ + ε₂` when
`R₁` is complete with error `ε₁` and every `R₂ path` is complete with error `ε₂`.

`R₁` is complete from the input relation to an intermediate relation `mid`, and each `R₂ path`
from `mid` to an output relation `output`. The composition is complete from the input relation to
`output`. The composed judgement reads the output statement and witness with the suffix's readers
at the split transcript. Both relations are plain: a caller whose intermediate relation depends
on the prefix path records that path in the intermediate statement.

## Proof outline

1. Rewrite the composed run as the boundary run (`Reduction.appendBoundaryRun`), which takes the
   prefix decision right after the prefix interaction. This is the hypothesis `hreorder`.
2. Split the boundary run into two stages (`simulateQ_bind`). The oracle routes the first
   stage's challenge queries to the prefix nodes of the appended protocol
   (`simulateQ_simulateQ_prefixQueries`). The honest event for this stage has probability at
   least `1 - ε₁`.
3. The second stage runs `R₂ path` from the ambient state that the prefix left
   (`simulateQ_simulateQ_suffixQueries`). The challenge handler has unit state, so each `R₂ path`
   must be complete from every ambient start state. The hypothesis `hglue` says that the witness
   that `R₂ path`'s completeness talks about is the one the prefix prover handed over. The suffix's
   honest event then has probability at least `1 - ε₂`, and it is the composed honest event
   (`splitJudgement_honest_append`).
4. Both halves succeed with probability at least `(1 - ε₁) (1 - ε₂)`, which is at least
   `1 - (ε₁ + ε₂)` (`ENNReal.one_sub_add_le_mul`).

## Main definitions

* `splitReadStatement`, `splitReadWitness`: the suffix's readers of the output statement and
  witness, applied at the split transcript.
* `Reduction.appendBoundaryRun`, `OracleReduction.appendBoundaryRun`: the composed run with the
  prefix decision taken right after the prefix interaction.

## Main statements

* `Reduction.append_completeness`: completeness of `R₁.append R₂`, from completeness of `R₁` and
  of each `R₂ path` and the hypotheses `hglue` and `hreorder`.
* `Reduction.append_completeness_of_pure`, `Reduction.append_completeness_of_stateless`: the same,
  with `hreorder` discharged when the prefix decision makes no ambient query or when the ambient
  implementation keeps no state.
* `Reduction.append_perfectCompleteness`: perfect completeness composes.
* `OracleReduction.append_completeness`, `OracleReduction.append_completeness_of_pure`,
  `OracleReduction.append_completeness_of_stateless`,
  `OracleReduction.append_perfectCompleteness`: the same for oracle reductions.
* `splitJudgement_honest_append`: on an appended run, the composed honest event is the suffix's.

## Implementation notes

The hypothesis `hreorder` can fail. The prefix decision of a composed run sees the ambient state
after the suffix interaction, and a suffix prover that advances a stateful counter oracle can make
it reject.

The oracle theorem needs no hypothesis on the certificate `compatible`. The boundary run outputs
the suffix's output data, and on an accepted run the composed output data agrees with it
(`OracleReduction.append_runOutcome_eq_onAccept`).
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

/-! ## The prefix decision at the boundary -/

section boundary

variable {ι σ : Type} {ambient : OracleSpec ι} {protocol₁ : Protocol}
  {protocol₂ : Path protocol₁ → Protocol}
  {StmtIn WitIn StmtMid WitMid StmtOut WitOut : Type}

/-- The run of `R₁.append R₂` with the prefix decision taken at the boundary: the standalone run
of `R₁`, then the standalone run of `(R₂ path).verifier.onAccept` on the prefix verdict against the
handed-over suffix prover. After a rejected prefix the suffix still interacts and then rejects.
Queries go to the run interface of the appended protocol. -/
def Reduction.appendBoundaryRun
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtMid WitMid)
    (R₂ : (path : Path protocol₁) →
      Reduction ambient (protocol₂ path) StmtMid WitMid StmtOut WitOut)
    (stmt : StmtIn) (w : WitIn) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles (protocol₁.append protocol₂)))
      (Outcome plainRoles (protocol₁.append protocol₂) (fun _ => StmtOut × WitOut) StmtOut) := do
  let o ← simulateQ (stageQueries ⟨prefixDraw plainRoles protocol₁ protocol₂
    QueryImpl.challengeWithCoins⟩)
    (R₁.runOutcome stmt w)
  let r ← simulateQ
    (stageQueries ⟨suffixDraw plainRoles protocol₁ protocol₂ QueryImpl.challengeWithCoins
      (Generic.Transcript.path o.1)⟩)
    ((R₂ (Generic.Transcript.path o.1)).verifier.onAccept.runWithCoins o.2.2
      ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1 o.2.1.2))
  pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, r.2.1, r.2.2⟩

/-- The boundary run is the prefix interaction, the prefix decision, the suffix interaction
against the handed-over suffix prover, and the suffix decision after acceptance. -/
theorem Reduction.appendBoundaryRun_eq
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtMid WitMid)
    (R₂ : (path : Path protocol₁) →
      Reduction ambient (protocol₂ path) StmtMid WitMid StmtOut WitOut)
    (stmt : StmtIn) (w : WitIn) :
    let full := unifSpec + (ambient + challengeSpec plainRoles (protocol₁.append protocol₂))
    let toFull : QueryImpl (unifSpec + ambient) (OracleComp full) := QueryImpl.proverWithCoins
    let draw : (c : ChallengeNode plainRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec plainRoles (protocol₁.append protocol₂) c) :=
      QueryImpl.challengeWithCoins
    R₁.appendBoundaryRun R₂ stmt w = (do
      let o ← Interaction.TwoParty.Lens.run protocol₁
        (Generic.ProverStrategy.simulate toFull (R₁.prover stmt w))
        (sampler plainRoles protocol₁ (prefixDraw plainRoles protocol₁ protocol₂ draw))
      let mid ← simulateQ QueryImpl.verifierWithCoins
        (R₁.verifier.verify stmt o.1).run
      let r ← Interaction.TwoParty.Lens.run _
        (Generic.ProverStrategy.simulate toFull
          ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1 o.2.1.2))
        (sampler plainRoles _ (suffixDraw plainRoles protocol₁ protocol₂ draw
          (Generic.Transcript.path o.1)))
      let v ← simulateQ QueryImpl.verifierWithCoins
        ((R₂ (Generic.Transcript.path o.1)).verifier.onAccept.verify mid
        r.1).run
      pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, r.2.1, v⟩) := by
  intro full toFull draw
  simp only [Reduction.appendBoundaryRun, Reduction.runOutcome, Verifier.runWithCoins,
    Verifier.liftWorld_self,
    simulateQ_bind, simulateQ_pure, bind_assoc, simulateQ_run_simulate_sampler,
    stageQueries_prover, stageQueries_challenge, stageQueries_verifier,
    LawfulMonad.pure_bind]
  rfl

/-- A prefix decision without ambient queries may be taken at the boundary: the two runs are
equal. -/
theorem Reduction.appendBoundaryRun_eq_of_pure
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtMid WitMid)
    (R₂ : (path : Path protocol₁) →
      Reduction ambient (protocol₂ path) StmtMid WitMid StmtOut WitOut)
    (stmt : StmtIn) (w : WitIn)
    (hpure : ∀ tr, ∃ r, (R₁.verifier.verify stmt tr).run = pure r) :
    (R₁.append R₂).runOutcome stmt w = R₁.appendBoundaryRun R₂ stmt w := by
  rw [Reduction.append_runOutcome, Reduction.appendBoundaryRun_eq]
  refine bind_congr fun o => ?_
  obtain ⟨r, hr⟩ := hpure o.1
  rw [hr, simulateQ_pure]
  rw [LawfulMonad.pure_bind]
  refine bind_congr fun x => ?_
  rw [LawfulMonad.pure_bind]

/-- With a stateless ambient implementation the prefix decision may be taken at the boundary:
the two experiments are equal in distribution. -/
theorem Reduction.appendBoundaryRun_evalDistEq_of_stateless
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtMid WitMid)
    (R₂ : (path : Path protocol₁) →
      Reduction ambient (protocol₂ path) StmtMid WitMid StmtOut WitOut)
    (stmt : StmtIn) (w : WitIn)
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp) :
    ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges)).experiment
        ((R₁.append R₂).runOutcome stmt w) =ᵈ
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges)).experiment
        (R₁.appendBoundaryRun R₂ stmt w) := by
  rw [Reduction.append_runOutcome, Reduction.appendBoundaryRun_eq]
  simp only [StatefulOracle.experiment_stateless_withImports, simulateQ_bind]
  refine EvalDistEq.bind (.refl _) fun _ => ?_
  refine EvalDistEq.bind (.refl _) fun _ => ?_
  exact EvalDistEq.bind_bind_swap _ _ _

end boundary

/-! ## Completeness -/

section completeness

variable {ι σ : Type} {ambient : OracleSpec ι} {protocol₁ : Protocol}
  {protocol₂ : Path protocol₁ → Protocol}
  {StmtIn WitIn StmtMid WitMid StmtOut WitOut : Type}

/-- Completeness of an appended reduction. `R₁` is complete from `inputRelation` to the
intermediate relation `mid` with error `ε₁`. Every `R₂ path` is complete from `mid` to `output`
with error `ε₂`, from every ambient state. Then `R₁.append R₂` is complete from `inputRelation` to
`output` with error `ε₁ + ε₂`.

The intermediate relation `mid` is plain: it is the same at every path of `protocol₁`, although
the suffix protocol `protocol₂ path` depends on the path. A caller whose intermediate relation
depends on the path records that path in the intermediate statement.

The hypothesis `hreorder` says that taking the prefix decision at the boundary leaves the
distribution of the experiment unchanged. `Reduction.append_completeness_of_pure` and
`Reduction.append_completeness_of_stateless` discharge it. -/
theorem Reduction.append_completeness
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtMid WitMid)
    (R₂ : (path : Path protocol₁) →
      Reduction ambient (protocol₂ path) StmtMid WitMid StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : StmtIn → WitIn → Prop) (mid : StmtMid → WitMid → Prop)
    (output : StmtOut → WitOut → Prop) {ε₁ ε₂ : ℝ≥0∞}
    (hreorder : ∀ stmt w, inputRelation stmt w →
      (world.prod (.ofStateless challenges)).experiment
        ((R₁.append R₂).runOutcome stmt w) =ᵈ
        (world.prod (.ofStateless challenges)).experiment
          (R₁.appendBoundaryRun R₂ stmt w))
    (h₁ : R₁.completeness
      (world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩))
        inputRelation mid ε₁)
    (h₂ : ∀ path state, (R₂ path).completeness
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩))
      mid output ε₂) :
    (R₁.append R₂).completeness (world.prod (.ofStateless challenges)) inputRelation output
      (ε₁ + ε₂) := by
  let : MeasurableSpace (Outcome plainRoles (protocol₁.append protocol₂)
    (fun _ => StmtOut × WitOut) StmtOut) := ⊤
  intro stmt w hrel
  change 1 - (ε₁ + ε₂) ≤ 𝒟[(world.prod (.ofStateless challenges)).experiment
    ((R₁.append R₂).runOutcome stmt w)] _
  rw [← prEvent_eq_evalDist_of_discrete, (hreorder stmt w hrel).prEvent_eq,
    Reduction.appendBoundaryRun, StatefulOracle.experiment, simulateQ_bind, runGame_bind,
    stageQueries_prefixDraw, simulateQ_simulateQ_prefixQueries]
  refine (ENNReal.one_sub_add_le_mul ε₁ ε₂).trans
    (mul_le_prEvent_bind_of_forall _ _
      (fun b => (OutputJudgement.ofProverOutput mid).honest b.1) _ ?_ ?_)
  · let : MeasurableSpace (Outcome plainRoles protocol₁ (fun _ => StmtMid × WitMid) StmtMid) := ⊤
    have h := h₁ stmt w hrel
    change 1 - ε₁ ≤ 𝒟[(world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
      challenges⟩)).experiment (R₁.runOutcome stmt w)] _ at h
    rw [← prEvent_eq_evalDist_of_discrete,
      StatefulOracle.experiment_eq_map_experimentWithState, prEvent_map] at h
    exact h
  · rintro ⟨⟨tr₁, ⟨t, w'⟩, verdict⟩, state⟩ hb
    obtain ⟨t', hverdict, hclaim, hr⟩ := OutputJudgement.ofProverOutput_honest_iff.mp hb
    dsimp only at hverdict hclaim hr
    subst hverdict hclaim
    dsimp only
    rw [LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run'_map', prEvent_map,
      stageQueries_suffixDraw, simulateQ_simulateQ_suffixQueries]
    erw [run'_simulateQ_prod_ofStateless, Verifier.onAccept_runWithCoins_some]
    have h := (h₂ (Generic.Transcript.path tr₁) state.1) t w' hr
    let : MeasurableSpace (Outcome plainRoles (protocol₂ (Generic.Transcript.path tr₁))
      (fun _ => StmtOut × WitOut) StmtOut) := ⊤
    change 1 - ε₂ ≤ 𝒟[(({ world with init := pure state.1 }).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges
          (Generic.Transcript.path tr₁)⟩)).experiment
      ((R₂ (Generic.Transcript.path tr₁)).runOutcome t w')] _ at h
    rw [← prEvent_eq_evalDist_of_discrete] at h
    exact h.trans (le_of_eq (prEvent_congr _ _ _ fun _ => Iff.rfl))

/-- Completeness of an appended reduction whose prefix decision makes no ambient query. -/
theorem Reduction.append_completeness_of_pure
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtMid WitMid)
    (R₂ : (path : Path protocol₁) →
      Reduction ambient (protocol₂ path) StmtMid WitMid StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : StmtIn → WitIn → Prop) (mid : StmtMid → WitMid → Prop)
    (output : StmtOut → WitOut → Prop) {ε₁ ε₂ : ℝ≥0∞}
    (hpure : ∀ stmt tr, ∃ r, (R₁.verifier.verify stmt tr).run = pure r)
    (h₁ : R₁.completeness
      (world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩))
        inputRelation mid ε₁)
    (h₂ : ∀ path state, (R₂ path).completeness
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩))
      mid output ε₂) :
    (R₁.append R₂).completeness (world.prod (.ofStateless challenges)) inputRelation output
      (ε₁ + ε₂) :=
  Reduction.append_completeness R₁ R₂ world challenges inputRelation mid output
    (fun stmt _ _ => Reduction.appendBoundaryRun_eq_of_pure R₁ R₂ stmt _ (hpure stmt) ▸ .refl _)
    h₁ h₂

/-- Completeness of an appended reduction under a stateless ambient implementation. -/
theorem Reduction.append_completeness_of_stateless
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtMid WitMid)
    (R₂ : (path : Path protocol₁) →
      Reduction ambient (protocol₂ path) StmtMid WitMid StmtOut WitOut)
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : StmtIn → WitIn → Prop) (mid : StmtMid → WitMid → Prop)
    (output : StmtOut → WitOut → Prop) {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : R₁.completeness
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod
        (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩)) inputRelation mid
          ε₁)
    (h₂ : ∀ path state, (R₂ path).completeness
      ((StatefulOracle.mk σ (pure state) (g.liftTarget _)).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩))
      mid output ε₂) :
    (R₁.append R₂).completeness
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges)) inputRelation
      output (ε₁ + ε₂) :=
  Reduction.append_completeness R₁ R₂ ⟨σ, init, g.liftTarget (StateT σ ProbComp)⟩
    challenges inputRelation mid output
    (fun stmt _ _ => Reduction.appendBoundaryRun_evalDistEq_of_stateless R₁ R₂ stmt _ init g
      challenges)
    h₁ h₂

/-- Perfect completeness of an appended reduction: two perfectly complete reductions compose to
a perfectly complete one, under the same decision-order hypothesis as
`Reduction.append_completeness`. -/
theorem Reduction.append_perfectCompleteness
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtMid WitMid)
    (R₂ : (path : Path protocol₁) →
      Reduction ambient (protocol₂ path) StmtMid WitMid StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : StmtIn → WitIn → Prop) (mid : StmtMid → WitMid → Prop)
    (output : StmtOut → WitOut → Prop)
    (hreorder : ∀ stmt w, inputRelation stmt w →
      (world.prod (.ofStateless challenges)).experiment
        ((R₁.append R₂).runOutcome stmt w) =ᵈ
        (world.prod (.ofStateless challenges)).experiment
          (R₁.appendBoundaryRun R₂ stmt w))
    (h₁ : R₁.completeness
      (world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩))
        inputRelation mid 0)
    (h₂ : ∀ path state, (R₂ path).completeness
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩))
      mid output 0) :
    (R₁.append R₂).completeness (world.prod (.ofStateless challenges)) inputRelation output 0 := by
  simpa only [add_zero] using Reduction.append_completeness R₁ R₂ world challenges inputRelation mid
    output hreorder h₁ h₂

end completeness

/-! ## Oracle reductions -/

section oracleBoundary

variable {ι σ : Type} {ambient : OracleSpec ι} {inputOracles : OracleBundle}
  {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol}
  {StmtIn WitIn StmtMid : Type} {middle : OracleBundle} {WitMid : Type}
  {StmtOut : Type} {outputOracles : OracleBundle} {WitOut : Type}

/-- The run of an appended oracle reduction with the prefix decision taken at the boundary: the
standalone run of `R₁`, then the standalone run of `(R₂ path).verifier.runOnAccept` on the prefix
verdict against the handed-over suffix prover. The output claim of an accepted run is the suffix
output claim. Queries go to the run interface of the appended protocol. -/
def OracleReduction.appendBoundaryRun
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) StmtMid middle WitMid StmtOut outputOracles WitOut)
    (stmt : StmtIn) (data : inputOracles.Data) (w : WitIn) :
    OracleComp (unifSpec + (ambient + challengeSpec oracleRoles (protocol₁.append protocol₂)))
      (Outcome oracleRoles (protocol₁.append protocol₂)
        (fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut)
        (OracleVerifier.Output StmtOut outputOracles)) := do
  let o ← simulateQ (stageQueries ⟨prefixDraw oracleRoles protocol₁ protocol₂
    QueryImpl.challengeWithCoins⟩)
    (R₁.runOutcome stmt data w)
  let r ← simulateQ
    (stageQueries ⟨suffixDraw oracleRoles protocol₁ protocol₂ QueryImpl.challengeWithCoins
      (Generic.Transcript.path o.1)⟩)
    ((R₂ (Generic.Transcript.path o.1)).verifier.runOnAccept o.2.2
      ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1.1 o.2.1.1.2 o.2.1.2))
  pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, r.2.1, r.2.2⟩

/-- The oracle boundary run is the prefix interaction, the prefix decision, the suffix
interaction against the handed-over suffix prover, and the suffix decision on the accepted
claim. -/
theorem OracleReduction.appendBoundaryRun_eq
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) StmtMid middle WitMid StmtOut outputOracles WitOut)
    (stmt : StmtIn) (data : inputOracles.Data) (w : WitIn) :
    let full := unifSpec + (ambient + challengeSpec oracleRoles (protocol₁.append protocol₂))
    let toFull : QueryImpl (unifSpec + ambient) (OracleComp full) := QueryImpl.proverWithCoins
    let draw : (c : ChallengeNode oracleRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec oracleRoles (protocol₁.append protocol₂) c) :=
      QueryImpl.challengeWithCoins
    R₁.appendBoundaryRun R₂ stmt data w = (do
      let o ← Interaction.TwoParty.Lens.run protocol₁
        (Generic.ProverStrategy.simulate toFull (R₁.prover stmt data w))
        (sampler oracleRoles protocol₁ (prefixDraw oracleRoles protocol₁ protocol₂ draw))
      let mid ← simulateQ QueryImpl.verifierWithCoins (R₁.verifier.verifyOn stmt data o.1)
      let r ← Interaction.TwoParty.Lens.run _
        (Generic.ProverStrategy.simulate toFull
          ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1.1 o.2.1.1.2 o.2.1.2))
        (sampler oracleRoles _ (suffixDraw oracleRoles protocol₁ protocol₂ draw
          (Generic.Transcript.path o.1)))
      let v ← simulateQ QueryImpl.verifierWithCoins
        ((R₂ (Generic.Transcript.path o.1)).verifier.verifyOnAccept
        (mid.map fun t => (t, R₁.verifier.outputOn stmt data o.1)) r.1)
      pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, r.2.1, v⟩) := by
  intro full toFull draw
  simp only [OracleReduction.appendBoundaryRun, OracleReduction.runOutcome,
    OracleVerifier.runWithCoins_eq_verifyOn, OracleVerifier.runOnAccept,
    simulateQ_bind, simulateQ_pure, bind_assoc, simulateQ_run_simulate_sampler,
    stageQueries_prover, stageQueries_challenge, stageQueries_verifier,
    LawfulMonad.pure_bind]
  rfl

/-- An appended oracle run whose prefix decision makes no ambient query may take that decision
at the boundary: the two runs are equal. -/
theorem OracleReduction.appendBoundaryRun_eq_of_pure
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) StmtMid middle WitMid StmtOut outputOracles WitOut)
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (stmt : StmtIn) (data : inputOracles.Data) (w : WitIn)
    (hpure : ∀ v d, ∃ r, R₁.verifier.verifyWith stmt v d = pure r) :
    (R₁.append R₂ compatible).runOutcome stmt data w = R₁.appendBoundaryRun R₂ stmt data w := by
  rw [OracleReduction.append_runOutcome_eq_onAccept, OracleReduction.appendBoundaryRun_eq]
  refine bind_congr fun o => ?_
  obtain ⟨r, hr⟩ := hpure (toView protocol₁ o.1) (data, viewMessages protocol₁ o.1)
  have hr' : R₁.verifier.verifyOn stmt data o.1 = pure r := hr
  rw [hr', simulateQ_pure]
  rw [LawfulMonad.pure_bind]
  refine bind_congr fun x => ?_
  rw [LawfulMonad.pure_bind]

/-- With a stateless ambient implementation an appended oracle run may take the prefix decision
at the boundary: the two experiments are equal in distribution. -/
theorem OracleReduction.appendBoundaryRun_evalDistEq_of_stateless
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) StmtMid middle WitMid StmtOut outputOracles WitOut)
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (stmt : StmtIn) (data : inputOracles.Data) (w : WitIn)
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec oracleRoles (protocol₁.append protocol₂)) ProbComp) :
    ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges)).experiment
        ((R₁.append R₂ compatible).runOutcome stmt data w) =ᵈ
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges)).experiment
        (R₁.appendBoundaryRun R₂ stmt data w) := by
  rw [OracleReduction.append_runOutcome_eq_onAccept, OracleReduction.appendBoundaryRun_eq]
  simp only [StatefulOracle.experiment_stateless_withImports, simulateQ_bind]
  refine EvalDistEq.bind (.refl _) fun _ => ?_
  refine EvalDistEq.bind (.refl _) fun _ => ?_
  exact EvalDistEq.bind_bind_swap _ _ _

end oracleBoundary

section oracleCompleteness

variable {ι σ : Type} {ambient : OracleSpec ι} {inputOracles : OracleBundle}
  {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol}
  {StmtIn WitIn StmtMid : Type} {middle : OracleBundle} {WitMid : Type}
  {StmtOut : Type} {outputOracles : OracleBundle} {WitOut : Type}

/-- Completeness of an appended oracle reduction, with error `ε₁ + ε₂`. This is
`Reduction.append_completeness` for oracle reductions. Claims carry their oracle data: the prefix
prover outputs a claim `c`, an intermediate statement with its oracle data, and a witness. The
relation `mid` judges claims with witnesses, and `output` judges the suffix output claims with
witnesses. Both are plain, as in `Reduction.append_completeness`: a caller whose intermediate
relation depends on the path of `protocol₁` records that path in the intermediate statement.

The hypothesis `hreorder` says that taking the prefix decision at the boundary
(`OracleReduction.appendBoundaryRun`) leaves the distribution of the experiment unchanged.
`OracleReduction.append_completeness_of_pure` and
`OracleReduction.append_completeness_of_stateless` discharge it.

The certificate `compatible` does not appear in the hypotheses. On an accepted run the composed
output data is the suffix output data (`OracleReduction.append_runOutcome_eq_onAccept`). -/
theorem OracleReduction.append_completeness
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) StmtMid middle WitMid StmtOut outputOracles WitOut)
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec oracleRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (mid : OracleVerifier.Output StmtMid middle → WitMid → Prop)
    (output : OracleVerifier.Output StmtOut outputOracles → WitOut → Prop) {ε₁ ε₂ : ℝ≥0∞}
    (hreorder : ∀ stmt w, inputRelation stmt w →
      (world.prod (.ofStateless challenges)).experiment
          ((R₁.append R₂ compatible).runOutcome stmt.1 stmt.2 w) =ᵈ
        (world.prod (.ofStateless challenges)).experiment
          (R₁.appendBoundaryRun R₂ stmt.1 stmt.2 w))
    (h₁ : R₁.completeness
      (world.prod (.ofStateless ⟨prefixDraw oracleRoles protocol₁ protocol₂ challenges⟩))
        inputRelation mid ε₁)
    (h₂ : ∀ path state, (R₂ path).completeness
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw oracleRoles protocol₁ protocol₂ challenges path⟩))
      mid output ε₂) :
    (R₁.append R₂ compatible).completeness
      (world.prod (.ofStateless challenges)) inputRelation output (ε₁ + ε₂) := by
  let : MeasurableSpace (Outcome oracleRoles (protocol₁.append protocol₂)
    (fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut)
    (OracleVerifier.Output StmtOut outputOracles)) := ⊤
  intro stmt w hrel
  change 1 - (ε₁ + ε₂) ≤ 𝒟[(world.prod (.ofStateless challenges)).experiment
    ((R₁.append R₂ compatible).runOutcome stmt.1 stmt.2 w)] _
  rw [← prEvent_eq_evalDist_of_discrete, (hreorder stmt w hrel).prEvent_eq,
    OracleReduction.appendBoundaryRun, StatefulOracle.experiment, simulateQ_bind, runGame_bind,
    stageQueries_prefixDraw, simulateQ_simulateQ_prefixQueries]
  refine (ENNReal.one_sub_add_le_mul ε₁ ε₂).trans
    (mul_le_prEvent_bind_of_forall _ _
      (fun b => (OutputJudgement.ofProverOutput mid).honest b.1) _ ?_ ?_)
  · let : MeasurableSpace (Outcome oracleRoles protocol₁
      (fun _ => OracleVerifier.Output StmtMid middle × WitMid)
      (OracleVerifier.Output StmtMid middle)) := ⊤
    have h := h₁ stmt w hrel
    change 1 - ε₁ ≤ 𝒟[(world.prod (.ofStateless ⟨prefixDraw oracleRoles protocol₁ protocol₂
      challenges⟩)).experiment (R₁.runOutcome stmt.1 stmt.2 w)] _ at h
    rw [← prEvent_eq_evalDist_of_discrete,
      StatefulOracle.experiment_eq_map_experimentWithState, prEvent_map] at h
    exact h
  · rintro ⟨⟨tr₁, ⟨c, w'⟩, verdict⟩, state⟩ hb
    obtain ⟨c', hverdict, hclaim, hr⟩ := OutputJudgement.ofProverOutput_honest_iff.mp hb
    dsimp only at hverdict hclaim hr
    subst hverdict hclaim
    dsimp only
    rw [LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run'_map', prEvent_map,
      stageQueries_suffixDraw, simulateQ_simulateQ_suffixQueries]
    erw [run'_simulateQ_prod_ofStateless, OracleVerifier.runOnAccept_some]
    have h := (h₂ (Generic.Transcript.path tr₁) state.1) c w' hr
    let : MeasurableSpace (Outcome oracleRoles (protocol₂ (Generic.Transcript.path tr₁))
      (fun _ => OracleVerifier.Output StmtOut outputOracles × WitOut)
      (OracleVerifier.Output StmtOut outputOracles)) := ⊤
    change 1 - ε₂ ≤ 𝒟[(({ world with init := pure state.1 }).prod
        (.ofStateless ⟨suffixDraw oracleRoles protocol₁ protocol₂ challenges
          (Generic.Transcript.path tr₁)⟩)).experiment
      ((R₂ (Generic.Transcript.path tr₁)).runOutcome c.1 c.2 w')] _ at h
    rw [← prEvent_eq_evalDist_of_discrete] at h
    exact h.trans (le_of_eq (prEvent_congr _ _ _ fun _ => Iff.rfl))

/-- Completeness of an appended oracle reduction whose prefix decision makes no ambient query. -/
theorem OracleReduction.append_completeness_of_pure
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) StmtMid middle WitMid StmtOut outputOracles WitOut)
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec oracleRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (mid : OracleVerifier.Output StmtMid middle → WitMid → Prop)
    (output : OracleVerifier.Output StmtOut outputOracles → WitOut → Prop) {ε₁ ε₂ : ℝ≥0∞}
    (hpure : ∀ stmt v d, ∃ r, R₁.verifier.verifyWith stmt v d = pure r)
    (h₁ : R₁.completeness
      (world.prod (.ofStateless ⟨prefixDraw oracleRoles protocol₁ protocol₂ challenges⟩))
        inputRelation mid ε₁)
    (h₂ : ∀ path state, (R₂ path).completeness
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw oracleRoles protocol₁ protocol₂ challenges path⟩))
      mid output ε₂) :
    (R₁.append R₂ compatible).completeness
      (world.prod (.ofStateless challenges)) inputRelation output (ε₁ + ε₂) :=
  OracleReduction.append_completeness R₁ R₂ compatible world challenges inputRelation mid output
    (fun stmt _ _ => OracleReduction.appendBoundaryRun_eq_of_pure R₁ R₂ compatible stmt.1
      stmt.2 _ (hpure stmt.1) ▸ .refl _)
    h₁ h₂

/-- Completeness of an appended oracle reduction under a stateless ambient implementation. -/
theorem OracleReduction.append_completeness_of_stateless
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) StmtMid middle WitMid StmtOut outputOracles WitOut)
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec oracleRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (mid : OracleVerifier.Output StmtMid middle → WitMid → Prop)
    (output : OracleVerifier.Output StmtOut outputOracles → WitOut → Prop) {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : R₁.completeness
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod
        (.ofStateless ⟨prefixDraw oracleRoles protocol₁ protocol₂ challenges⟩)) inputRelation mid
          ε₁)
    (h₂ : ∀ path state, (R₂ path).completeness
      ((StatefulOracle.mk σ (pure state) (g.liftTarget _)).prod
        (.ofStateless ⟨suffixDraw oracleRoles protocol₁ protocol₂ challenges path⟩))
      mid output ε₂) :
    (R₁.append R₂ compatible).completeness
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges))
      inputRelation output (ε₁ + ε₂) :=
  OracleReduction.append_completeness R₁ R₂ compatible ⟨σ, init, g.liftTarget (StateT σ ProbComp)⟩
    challenges inputRelation mid output
    (fun stmt _ _ => OracleReduction.appendBoundaryRun_evalDistEq_of_stateless R₁ R₂ compatible
      stmt.1 stmt.2 _ init g challenges)
    h₁ h₂

/-- Perfect completeness of an appended oracle reduction, under the same decision-order
hypothesis as `OracleReduction.append_completeness`. -/
theorem OracleReduction.append_perfectCompleteness
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) StmtMid middle WitMid StmtOut outputOracles WitOut)
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec oracleRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (mid : OracleVerifier.Output StmtMid middle → WitMid → Prop)
    (output : OracleVerifier.Output StmtOut outputOracles → WitOut → Prop)
    (hreorder : ∀ stmt w, inputRelation stmt w →
      (world.prod (.ofStateless challenges)).experiment
          ((R₁.append R₂ compatible).runOutcome stmt.1 stmt.2 w) =ᵈ
        (world.prod (.ofStateless challenges)).experiment
          (R₁.appendBoundaryRun R₂ stmt.1 stmt.2 w))
    (h₁ : R₁.completeness
      (world.prod (.ofStateless ⟨prefixDraw oracleRoles protocol₁ protocol₂ challenges⟩))
        inputRelation mid 0)
    (h₂ : ∀ path state, (R₂ path).completeness
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw oracleRoles protocol₁ protocol₂ challenges path⟩))
      mid output 0) :
    (R₁.append R₂ compatible).completeness
      (world.prod (.ofStateless challenges)) inputRelation output 0 := by
  simpa only [add_zero] using OracleReduction.append_completeness R₁ R₂ compatible world
    challenges inputRelation mid output hreorder h₁ h₂

end oracleCompleteness

end Interactive
