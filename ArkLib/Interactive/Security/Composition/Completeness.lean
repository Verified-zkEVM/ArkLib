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

`R₁` is complete from the input relation to an intermediate relation family `mid`, and each
`R₂ path` from `mid path` to an output relation family `outputRelation path`. The composition is
complete from the input relation to `splitRelation outputRelation`, the suffix relation at the
split path. The composed judgement reads the output statement and witness with the suffix's readers
at the split transcript.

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

* `splitRelation`: the output relation of an appended protocol, the suffix relation at the split
  path.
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

/-! ## Judging appended outcomes -/

section judgement

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
  {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
  {U : (path' : Path protocol₁) → Path (protocol₂ path') → Type}
  {Out : (path' : Path protocol₁) → Generic.Transcript roles (protocol₂ path') → Type}

/-- The output relation of an appended protocol: the suffix relation at the split path. -/
abbrev splitRelation (output : (path : Path protocol₁) → Relation.Family (Path
    (protocol₂ path)) (U path)) :
    Relation.Family (Path (protocol₁.append protocol₂)) (splitFamily U) :=
  fun q => output (Path.split protocol₁ protocol₂ q).1 (Path.split protocol₁ protocol₂ q).2

/-- The suffix outcome inside an outcome of an appended protocol: the suffix part of the
transcript, the prover output and the verdict transported to the paths of the split transcript. -/
def suffixOutcome (obs : Outcome roles (protocol₁.append protocol₂) (splitOut Out)
    (splitFamily U)) :
    Outcome roles (protocol₂ (Generic.Transcript.split protocol₁ protocol₂ obs.1).1.path) (Out _) (U
      _) :=
  ⟨(Generic.Transcript.split protocol₁ protocol₂ obs.1).2, obs.2.1,
    obs.2.2.map (sigmaCast U (Generic.Transcript.split_paths_eq obs.1).symm)⟩

/-- Read the prover's optional claim with the suffix's reader and transport it to the appended
path. -/
def splitReadStatement (readStatement : ∀ path tr, Out path tr → Option (U path tr.path))
    (tr : Generic.Transcript roles (protocol₁.append protocol₂)) (out : splitOut Out tr) : Option
      (splitFamily U tr.path) :=
  (readStatement _ _ out).map (sigmaCast U (Generic.Transcript.split_paths_eq tr))

/-- Read the output witness of an appended protocol with the suffix's reader on the suffix
outcome. -/
def splitReadWitness (output : (path : Path protocol₁) → Relation.Family (Path
    (protocol₂ path)) (U path))
    (readWitness : ∀ path, ∀ obs : Outcome roles (protocol₂ path) (Out path) (U path), ∀ t,
      obs.2.2 = some t → Option ((output path (Generic.Transcript.path obs.1)).Witness t))
    (obs : Outcome roles (protocol₁.append protocol₂) (splitOut Out) (splitFamily U))
      (t : splitFamily U obs.1.path)
    (h : obs.2.2 = some t) : Option ((splitRelation output obs.1.path).Witness t) :=
  Relation.pairWitness (F := U) output (Generic.Transcript.split_paths_eq obs.1) obs.2.2
    (fun t ht => readWitness _ (suffixOutcome obs) t ht) t h

variable (output : (path : Path protocol₁) → Relation.Family (Path (protocol₂ path))
    (U path))
  (readStatement : ∀ path tr, Out path tr → Option (U path tr.path))
  (readWitness : ∀ path, ∀ obs : Outcome roles (protocol₂ path) (Out path) (U path), ∀ t,
    obs.2.2 = some t → Option ((output path (Generic.Transcript.path obs.1)).Witness t))

/-- An outcome of an appended protocol is honest exactly when its suffix outcome is honest for
the suffix judgement. -/
theorem splitJudgement_honest_iff
    (obs : Outcome roles (protocol₁.append protocol₂) (splitOut Out) (splitFamily U)) :
    (OutputJudgement.ofOutcome (splitRelation output)
        (splitReadStatement readStatement)
        (splitReadWitness output readWitness)).honest obs ↔
      (OutputJudgement.ofOutcome (output _) (readStatement _)
        (readWitness _)).honest
        (suffixOutcome obs) := by
  simp only [OutputJudgement.honest, OutputJudgement.ofOutcome]
  exact Relation.pairWitness_honest_iff (F := U) output
    (Generic.Transcript.split_paths_eq obs.1) obs.2.2 (readStatement _ _ obs.2.1) _

/-- The suffix honest event respects equal paths, transcripts, outputs and verdicts. -/
theorem suffixHonest_congr {path path' : Path protocol₁} {tr : Generic.Transcript roles (protocol₂
    path)}
    {tr' : Generic.Transcript roles (protocol₂ path')} {out : Out path tr} {out' : Out path' tr'}
    {v : Option (U path tr.path)} {v' : Option (U path' tr'.path)}
    (htr : (⟨path, tr⟩ : (path : Path protocol₁) × Generic.Transcript roles (protocol₂ path)) =
      ⟨path',
      tr'⟩) (hout : HEq out out')
    (hv : HEq v v') :
    (OutputJudgement.ofOutcome (output path)
        (readStatement path) (readWitness path)).honest
        ⟨tr, out, v⟩ ↔
      (OutputJudgement.ofOutcome (output path')
        (readStatement path') (readWitness path')).honest
        ⟨tr', out', v'⟩ := by
  cases htr
  cases hout
  cases hv
  rfl

/-- On an appended run, the composed honest event is the suffix honest event on the suffix
part. -/
theorem splitJudgement_honest_append (tr₁ : Generic.Transcript roles protocol₁)
    (tr₂ : Generic.Transcript roles (protocol₂ tr₁.path)) (out : Out tr₁.path tr₂) (v : Option
      (U tr₁.path tr₂.path)) :
    (OutputJudgement.ofOutcome (splitRelation output)
        (splitReadStatement readStatement)
        (splitReadWitness output readWitness)).honest
        ⟨Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂, splitOut.ofAppend Out tr₁ tr₂ out,
          v.map (sigmaCast U (Generic.Transcript.paths_eq_split_append tr₁ tr₂))⟩ ↔
      (OutputJudgement.ofOutcome (output tr₁.path)
        (readStatement tr₁.path)
        (readWitness tr₁.path)).honest ⟨tr₂, out, v⟩ := by
  rw [splitJudgement_honest_iff]
  refine suffixHonest_congr output readStatement readWitness ?_
    (splitOut.ofAppend_heq Out tr₁ tr₂ out) ?_
  · exact congrArg (fun z : (t : Generic.Transcript roles protocol₁) × Generic.Transcript roles
      (protocol₂ t.path)
    =>
      (⟨z.1.path, z.2⟩ : (path : Path protocol₁) × Generic.Transcript roles (protocol₂ path)))
      (Generic.Transcript.split_append protocol₁ protocol₂ tr₁ tr₂)
  · exact (option_map_sigmaCast_heq _ _ _).trans (option_map_sigmaCast_heq _ _ _)

end judgement

/-! ## The prefix decision at the boundary -/

section boundary

variable {ι σ : Type} {ambient : OracleSpec ι} {protocol₁ : Protocol} {protocol₂ : Path protocol₁ →
    Protocol}
  {StmtIn : Type} {WitIn : StmtIn → Type} {StmtOut : Path protocol₁ → Type} {W₂ :
    (path : Path protocol₁) → StmtOut path → Type}
  {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
  {Out : (path : Path protocol₁) → Generic.Transcript plainRoles (protocol₂ path) → Type}

/-- The run of `R₁.append R₂` with the prefix decision taken at the boundary: the standalone run
of `R₁`, then the standalone run of `(R₂ path).verifier.onAccept` on the prefix verdict against the
handed-over suffix prover. After a rejected prefix the suffix still interacts and then rejects.
Queries go to the run interface of the appended protocol. -/
def Reduction.appendBoundaryRun
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtOut (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t))
    (R₂ : (path : Path protocol₁) → Reduction ambient (protocol₂ path) (StmtOut path) (W₂ path)
      (U path) (Out path))
    (stmt : StmtIn) (w : WitIn stmt) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles (protocol₁.append protocol₂)))
      (Outcome plainRoles (protocol₁.append protocol₂) (splitOut Out) (splitFamily U)) := do
  let o ← simulateQ (stageQueries ⟨prefixDraw plainRoles protocol₁ protocol₂
    QueryImpl.challengeWithCoins⟩)
    (R₁.runOutcome stmt w)
  let r ← simulateQ
    (stageQueries ⟨suffixDraw plainRoles protocol₁ protocol₂ QueryImpl.challengeWithCoins
      (Generic.Transcript.path o.1)⟩)
    ((R₂ (Generic.Transcript.path o.1)).verifier.onAccept.runWithCoins o.2.2
      ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1 o.2.1.2))
  pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, splitOut.ofAppend Out o.1 r.1 r.2.1,
    r.2.2.map (sigmaCast U (Generic.Transcript.paths_eq_split_append o.1 r.1))⟩

/-- The boundary run is the prefix interaction, the prefix decision, the suffix interaction
against the handed-over suffix prover, and the suffix decision after acceptance. -/
theorem Reduction.appendBoundaryRun_eq
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtOut (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t))
    (R₂ : (path : Path protocol₁) → Reduction ambient (protocol₂ path) (StmtOut path) (W₂ path)
      (U path) (Out path))
    (stmt : StmtIn) (w : WitIn stmt) :
    let full := unifSpec + (ambient + challengeSpec plainRoles (protocol₁.append protocol₂))
    let toFull : QueryImpl (unifSpec + ambient) (OracleComp full) := QueryImpl.proverWithCoins
    let draw : (c : ChallengeNode plainRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec plainRoles (protocol₁.append protocol₂) c) :=
      QueryImpl.challengeWithCoins
    R₁.appendBoundaryRun R₂ stmt w = (do
      let o ← Interaction.TwoParty.Lens.run protocol₁ (Generic.Prover.simulate toFull (R₁.prover
        stmt w))
        (sampler plainRoles protocol₁ (prefixDraw plainRoles protocol₁ protocol₂ draw))
      let mid ← simulateQ QueryImpl.verifierWithCoins (R₁.verifier.decide stmt
        (Generic.Transcript.path o.1)
        (toPlainView protocol₁ o.1)).run
      let r ← Interaction.TwoParty.Lens.run _
        (Generic.Prover.simulate toFull ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1 o.2.1.2))
        (sampler plainRoles _ (suffixDraw plainRoles protocol₁ protocol₂ draw
          (Generic.Transcript.path
          o.1)))
      let v ← simulateQ QueryImpl.verifierWithCoins
        ((R₂ (Generic.Transcript.path o.1)).verifier.onAccept.decide mid
        (Generic.Transcript.path r.1) (toPlainView _ r.1)).run
      pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, splitOut.ofAppend Out o.1 r.1
        r.2.1,
        v.map (sigmaCast U (Generic.Transcript.paths_eq_split_append o.1 r.1))⟩) := by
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
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtOut (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t))
    (R₂ : (path : Path protocol₁) → Reduction ambient (protocol₂ path) (StmtOut path) (W₂ path)
      (U path) (Out path))
    (stmt : StmtIn) (w : WitIn stmt)
    (hpure : ∀ path v, ∃ r, (R₁.verifier.decide stmt path v).run = pure r) :
    (R₁.append R₂).runOutcome stmt w = R₁.appendBoundaryRun R₂ stmt w := by
  rw [Reduction.append_runOutcome, Reduction.appendBoundaryRun_eq]
  refine bind_congr fun o => ?_
  obtain ⟨r, hr⟩ := hpure (Generic.Transcript.path o.1) (toPlainView protocol₁ o.1)
  rw [hr, simulateQ_pure]
  rw [LawfulMonad.pure_bind]
  refine bind_congr fun x => ?_
  rw [LawfulMonad.pure_bind]

/-- With a stateless ambient implementation the prefix decision may be taken at the boundary:
the two experiments are equal in distribution. -/
theorem Reduction.appendBoundaryRun_evalDistEq_of_stateless
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtOut (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t))
    (R₂ : (path : Path protocol₁) → Reduction ambient (protocol₂ path) (StmtOut path) (W₂ path)
      (U path) (Out path))
    (stmt : StmtIn) (w : WitIn stmt)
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

variable {ι σ : Type} {ambient : OracleSpec ι} {protocol₁ : Protocol} {protocol₂ : Path protocol₁ →
    Protocol}
  {StmtIn : Type} {WitIn : StmtIn → Type} {StmtOut : Path protocol₁ → Type} {W₂ :
    (path : Path protocol₁) → StmtOut path → Type}
  {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
  {Out : (path : Path protocol₁) → Generic.Transcript plainRoles (protocol₂ path) → Type}

/-- Completeness of an appended reduction. `R₁` is complete from `inputRelation` to the
intermediate relation `mid` with error `ε₁`, where the prover's output statement is the statement
it hands over. Every `R₂ path` is complete from `mid path` to `outputRelation path` with error
`ε₂`, from every ambient state. Then `R₁.append R₂` is complete from `inputRelation` to
`splitRelation outputRelation` with error `ε₁ + ε₂`.

Two hypotheses connect the halves.

* `hglue`: on an honest prefix outcome, which hands over `⟨t, w⟩` and is accepted with `t`, the
  intermediate witness read from it converts back to `w` under `witness₂`. The suffix prover in
  the composed run is then the one that `R₂ path`'s completeness covers.
* `hreorder`: taking the prefix decision at the boundary leaves the distribution of the experiment
  unchanged. `Reduction.append_completeness_of_pure` and
  `Reduction.append_completeness_of_stateless` discharge it. -/
theorem Reduction.append_completeness
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtOut (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t))
    (R₂ : (path : Path protocol₁) → Reduction ambient (protocol₂ path) (StmtOut path) (W₂ path)
      (U path) (Out path))
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : Relation StmtIn) (mid : Relation.Family (Path protocol₁) StmtOut)
    (output : (path : Path protocol₁) → Relation.Family (Path (protocol₂ path)) (U path))
    (readWitness₁ : ∀ obs : Outcome plainRoles protocol₁ (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t) StmtOut,
      ∀ t, obs.2.2 = some t → Option ((mid (Generic.Transcript.path obs.1)).Witness t))
    (readStatement : ∀ path tr, Out path tr → Option (U path tr.path))
    (readWitness : ∀ path, ∀ obs : Outcome plainRoles (protocol₂ path) (Out path) (U path), ∀ t,
      obs.2.2 = some t → Option ((output path (Generic.Transcript.path obs.1)).Witness t))
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (witness₂ : ∀ path t, (mid path).Witness t → W₂ path t) {ε₁ ε₂ : ℝ≥0∞}
    (hreorder : ∀ stmt w, inputRelation.rel stmt w →
      (world.prod (.ofStateless challenges)).experiment
        ((R₁.append R₂).runOutcome stmt (witness stmt w)) =ᵈ
        (world.prod (.ofStateless challenges)).experiment
          (R₁.appendBoundaryRun R₂ stmt (witness stmt w)))
    (hglue : ∀ tr t w decoded, readWitness₁ ⟨tr, ⟨t, w⟩, some t⟩ t rfl = some decoded →
      (mid (Generic.Transcript.path tr)).rel t decoded → witness₂ _ t decoded = w)
    (h₁ : R₁.completeness
      (world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩))
        inputRelation mid
      (fun _ o => some o.1) readWitness₁ witness ε₁)
    (h₂ : ∀ path state, (R₂ path).completeness
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩))
      (mid path) (output path) (readStatement path) (readWitness path) (witness₂ path) ε₂) :
    (R₁.append R₂).completeness (world.prod (.ofStateless challenges)) inputRelation (splitRelation
      output)
      (splitReadStatement readStatement) (splitReadWitness output readWitness) witness
      (ε₁ + ε₂) := by
  let : MeasurableSpace (Outcome plainRoles (protocol₁.append protocol₂) (splitOut Out)
    (splitFamily U)) := ⊤
  intro stmt w hrel
  change 1 - (ε₁ + ε₂) ≤ 𝒟[(world.prod (.ofStateless challenges)).experiment
    ((R₁.append R₂).runOutcome stmt (witness stmt w))] _
  rw [← prEvent_eq_evalDist_of_discrete, (hreorder stmt w hrel).prEvent_eq,
    Reduction.appendBoundaryRun, StatefulOracle.experiment, simulateQ_bind, runGame_bind,
    stageQueries_prefixDraw, simulateQ_simulateQ_prefixQueries]
  refine (ENNReal.one_sub_add_le_mul ε₁ ε₂).trans
    (mul_le_prEvent_bind_of_forall _ _ (fun b => (OutputJudgement.ofOutcome mid
      (fun _ o => some o.1) readWitness₁).honest b.1) _ ?_ ?_)
  · let : MeasurableSpace (Outcome plainRoles protocol₁ (fun tr => (t : StmtOut tr.path)
    × W₂ tr.path t) StmtOut) := ⊤
    have h := h₁ stmt w hrel
    change 1 - ε₁ ≤ 𝒟[(world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂
      challenges⟩)).experiment
      (R₁.runOutcome stmt (witness stmt w))] _ at h
    rw [← prEvent_eq_evalDist_of_discrete,
      StatefulOracle.experiment_eq_map_experimentWithState, prEvent_map] at h
    exact h
  · rintro ⟨⟨tr₁, ⟨t, w'⟩, verdict⟩, state⟩ hb
    change ∃ t' : StmtOut (Generic.Transcript.path tr₁), ∃ hv : verdict = some t', some t = some t'
      ∧
      ∃ decoded, readWitness₁ ⟨tr₁, ⟨t, w'⟩, verdict⟩ t' hv = some decoded ∧
        (mid (Generic.Transcript.path tr₁)).rel t' decoded at hb
    simp only [Option.some.injEq] at hb
    obtain ⟨t', rfl, rfl, decoded, hread, hr⟩ := hb
    have hw := hglue tr₁ t w' decoded hread hr
    dsimp only
    rw [LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run'_map', prEvent_map,
      stageQueries_suffixDraw, simulateQ_simulateQ_suffixQueries]
    erw [run'_simulateQ_prod_ofStateless, Verifier.onAccept_runWithCoins_some]
    have h := (h₂ (Generic.Transcript.path tr₁) state.1) t _ hr
    let : MeasurableSpace (Outcome plainRoles (protocol₂ (Generic.Transcript.path tr₁)) (Out _) (U
      _)) := ⊤
    change 1 - ε₂ ≤ 𝒟[(({ world with init := pure state.1 }).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges (Generic.Transcript.path
          tr₁)⟩)).experiment
      ((R₂ (Generic.Transcript.path tr₁)).runOutcome t (witness₂ _ t _))] _ at h
    rw [← prEvent_eq_evalDist_of_discrete, hw] at h
    refine h.trans (le_of_eq (prEvent_congr _ _ _ fun r => ?_))
    rcases r with ⟨tr₂, out, v⟩
    exact (splitJudgement_honest_append output readStatement readWitness tr₁ tr₂ out v).symm

/-- Completeness of an appended reduction whose prefix decision makes no ambient query. -/
theorem Reduction.append_completeness_of_pure
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtOut (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t))
    (R₂ : (path : Path protocol₁) → Reduction ambient (protocol₂ path) (StmtOut path) (W₂ path)
      (U path) (Out path))
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : Relation StmtIn) (mid : Relation.Family (Path protocol₁) StmtOut)
    (output : (path : Path protocol₁) → Relation.Family (Path (protocol₂ path)) (U path))
    (readWitness₁ : ∀ obs : Outcome plainRoles protocol₁ (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t) StmtOut,
      ∀ t, obs.2.2 = some t → Option ((mid (Generic.Transcript.path obs.1)).Witness t))
    (readStatement : ∀ path tr, Out path tr → Option (U path tr.path))
    (readWitness : ∀ path, ∀ obs : Outcome plainRoles (protocol₂ path) (Out path) (U path), ∀ t,
      obs.2.2 = some t → Option ((output path (Generic.Transcript.path obs.1)).Witness t))
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (witness₂ : ∀ path t, (mid path).Witness t → W₂ path t) {ε₁ ε₂ : ℝ≥0∞}
    (hpure : ∀ stmt path v, ∃ r, (R₁.verifier.decide stmt path v).run = pure r)
    (hglue : ∀ tr t w decoded, readWitness₁ ⟨tr, ⟨t, w⟩, some t⟩ t rfl = some decoded →
      (mid (Generic.Transcript.path tr)).rel t decoded → witness₂ _ t decoded = w)
    (h₁ : R₁.completeness
      (world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩))
        inputRelation mid
      (fun _ o => some o.1) readWitness₁ witness ε₁)
    (h₂ : ∀ path state, (R₂ path).completeness
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩))
      (mid path) (output path) (readStatement path) (readWitness path) (witness₂ path) ε₂) :
    (R₁.append R₂).completeness (world.prod (.ofStateless challenges)) inputRelation (splitRelation
      output)
      (splitReadStatement readStatement) (splitReadWitness output readWitness) witness
      (ε₁ + ε₂) :=
  Reduction.append_completeness R₁ R₂ world challenges inputRelation mid output readWitness₁
    readStatement readWitness witness witness₂
    (fun stmt _ _ => Reduction.appendBoundaryRun_eq_of_pure R₁ R₂ stmt _ (hpure stmt) ▸ .refl _)
    hglue h₁ h₂

/-- Completeness of an appended reduction under a stateless ambient implementation. -/
theorem Reduction.append_completeness_of_stateless
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtOut (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t))
    (R₂ : (path : Path protocol₁) → Reduction ambient (protocol₂ path) (StmtOut path) (W₂ path)
      (U path) (Out path))
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : Relation StmtIn) (mid : Relation.Family (Path protocol₁) StmtOut)
    (output : (path : Path protocol₁) → Relation.Family (Path (protocol₂ path)) (U path))
    (readWitness₁ : ∀ obs : Outcome plainRoles protocol₁ (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t) StmtOut,
      ∀ t, obs.2.2 = some t → Option ((mid (Generic.Transcript.path obs.1)).Witness t))
    (readStatement : ∀ path tr, Out path tr → Option (U path tr.path))
    (readWitness : ∀ path, ∀ obs : Outcome plainRoles (protocol₂ path) (Out path) (U path), ∀ t,
      obs.2.2 = some t → Option ((output path (Generic.Transcript.path obs.1)).Witness t))
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (witness₂ : ∀ path t, (mid path).Witness t → W₂ path t) {ε₁ ε₂ : ℝ≥0∞}
    (hglue : ∀ tr t w decoded, readWitness₁ ⟨tr, ⟨t, w⟩, some t⟩ t rfl = some decoded →
      (mid (Generic.Transcript.path tr)).rel t decoded → witness₂ _ t decoded = w)
    (h₁ : R₁.completeness
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod
        (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩)) inputRelation mid
          (fun _ o => o.1)
          readWitness₁ witness ε₁)
    (h₂ : ∀ path state, (R₂ path).completeness
      ((StatefulOracle.mk σ (pure state) (g.liftTarget _)).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩))
      (mid path) (output path) (readStatement path) (readWitness path) (witness₂ path) ε₂) :
    (R₁.append R₂).completeness
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges)) inputRelation
      (splitRelation output) (splitReadStatement readStatement)
      (splitReadWitness output readWitness) witness (ε₁ + ε₂) :=
  Reduction.append_completeness R₁ R₂ ⟨σ, init, g.liftTarget (StateT σ ProbComp)⟩
    challenges inputRelation mid output readWitness₁
    readStatement readWitness witness witness₂
    (fun stmt _ _ => Reduction.appendBoundaryRun_evalDistEq_of_stateless R₁ R₂ stmt _ init g
      challenges)
    hglue h₁ h₂

/-- Perfect completeness of an appended reduction: two perfectly complete reductions compose to
a perfectly complete one, under the same glue and decision-order hypotheses as
`Reduction.append_completeness`. -/
theorem Reduction.append_perfectCompleteness
    (R₁ : Reduction ambient protocol₁ StmtIn WitIn StmtOut (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t))
    (R₂ : (path : Path protocol₁) → Reduction ambient (protocol₂ path) (StmtOut path) (W₂ path)
      (U path) (Out path))
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec plainRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : Relation StmtIn) (mid : Relation.Family (Path protocol₁) StmtOut)
    (output : (path : Path protocol₁) → Relation.Family (Path (protocol₂ path)) (U path))
    (readWitness₁ : ∀ obs : Outcome plainRoles protocol₁ (fun tr => (t : StmtOut tr.path)
      × W₂ tr.path t) StmtOut,
      ∀ t, obs.2.2 = some t → Option ((mid (Generic.Transcript.path obs.1)).Witness t))
    (readStatement : ∀ path tr, Out path tr → Option (U path tr.path))
    (readWitness : ∀ path, ∀ obs : Outcome plainRoles (protocol₂ path) (Out path) (U path), ∀ t,
      obs.2.2 = some t → Option ((output path (Generic.Transcript.path obs.1)).Witness t))
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (witness₂ : ∀ path t, (mid path).Witness t → W₂ path t)
    (hreorder : ∀ stmt w, inputRelation.rel stmt w →
      (world.prod (.ofStateless challenges)).experiment
        ((R₁.append R₂).runOutcome stmt (witness stmt w)) =ᵈ
        (world.prod (.ofStateless challenges)).experiment
          (R₁.appendBoundaryRun R₂ stmt (witness stmt w)))
    (hglue : ∀ tr t w decoded, readWitness₁ ⟨tr, ⟨t, w⟩, some t⟩ t rfl = some decoded →
      (mid (Generic.Transcript.path tr)).rel t decoded → witness₂ _ t decoded = w)
    (h₁ : R₁.completeness
      (world.prod (.ofStateless ⟨prefixDraw plainRoles protocol₁ protocol₂ challenges⟩))
        inputRelation mid
      (fun _ o => some o.1) readWitness₁ witness 0)
    (h₂ : ∀ path state, (R₂ path).completeness
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw plainRoles protocol₁ protocol₂ challenges path⟩))
      (mid path) (output path) (readStatement path) (readWitness path) (witness₂ path) 0) :
    (R₁.append R₂).completeness (world.prod (.ofStateless challenges)) inputRelation (splitRelation
      output)
      (splitReadStatement readStatement) (splitReadWitness output readWitness) witness 0 := by
  simpa only [add_zero] using Reduction.append_completeness R₁ R₂ world challenges inputRelation mid
    output readWitness₁ readStatement readWitness witness witness₂ hreorder hglue h₁ h₂

end completeness

/-! ## Oracle reductions -/

section oracleBoundary

variable {ι σ : Type} {ambient : OracleSpec ι} {inputOracles : OracleBundle}
  {protocol₁ : OracleProtocol} {protocol₂ : Path protocol₁ → OracleProtocol}
  {StmtIn : Type} {WitIn : StmtIn × inputOracles.Data → Type} {StmtOut : Path protocol₁ → Type}
  {middle : Path protocol₁ → OracleBundle}
  {W₂ : (path' : Path protocol₁) → StmtOut path' × (middle path').Data → Type}
  {U : (path' : Path protocol₁) → Path (protocol₂ path') → Type}
  {outputOracles : (path' : Path protocol₁) → Path (protocol₂ path') → OracleBundle}
  {Out : (path' : Path protocol₁) → Generic.Transcript oracleRoles (protocol₂ path') → Type}

/-- The run of an appended oracle reduction with the prefix decision taken at the boundary: the
standalone run of `R₁`, then the standalone run of `(R₂ path).verifier.runOnAccept` on the prefix
verdict against the handed-over suffix prover. The output claim of an accepted run is the suffix
output claim, transported to the split path. Queries go to the run interface of the appended
protocol. -/
def OracleReduction.appendBoundaryRun
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtOut middle
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c))
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) (StmtOut path) (middle path) (W₂ path) (U path)
        (outputOracles path) (Out path))
    (stmt : StmtIn) (data : inputOracles.Data) (w : WitIn (stmt, data)) :
    OracleComp (unifSpec + (ambient + challengeSpec oracleRoles (protocol₁.append protocol₂)))
      (Outcome oracleRoles (protocol₁.append protocol₂) (splitOut Out)
        (splitFamily fun path q => OracleVerifier.Output (U path) (outputOracles path) q)) := do
  let o ← simulateQ (stageQueries ⟨prefixDraw oracleRoles protocol₁ protocol₂
    QueryImpl.challengeWithCoins⟩)
    (R₁.runOutcome stmt data w)
  let r ← simulateQ
    (stageQueries ⟨suffixDraw oracleRoles protocol₁ protocol₂ QueryImpl.challengeWithCoins
      (Generic.Transcript.path o.1)⟩)
    ((R₂ (Generic.Transcript.path o.1)).verifier.runOnAccept o.2.2
      ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1.1 o.2.1.1.2 o.2.1.2))
  pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, splitOut.ofAppend Out o.1 r.1 r.2.1,
    r.2.2.map (sigmaCast (fun path q => OracleVerifier.Output (U path) (outputOracles path) q)
      (Generic.Transcript.paths_eq_split_append o.1 r.1))⟩

/-- The oracle boundary run is the prefix interaction, the prefix decision, the suffix
interaction against the handed-over suffix prover, and the suffix decision on the accepted
claim. -/
theorem OracleReduction.appendBoundaryRun_eq
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtOut middle
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c))
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) (StmtOut path) (middle path) (W₂ path) (U path)
        (outputOracles path) (Out path))
    (stmt : StmtIn) (data : inputOracles.Data) (w : WitIn (stmt, data)) :
    let full := unifSpec + (ambient + challengeSpec oracleRoles (protocol₁.append protocol₂))
    let toFull : QueryImpl (unifSpec + ambient) (OracleComp full) := QueryImpl.proverWithCoins
    let draw : (c : ChallengeNode oracleRoles (protocol₁.append protocol₂)) →
        OracleComp full (challengeSpec oracleRoles (protocol₁.append protocol₂) c) :=
      QueryImpl.challengeWithCoins
    R₁.appendBoundaryRun R₂ stmt data w = (do
      let o ← Interaction.TwoParty.Lens.run protocol₁ (Generic.Prover.simulate toFull (R₁.prover
        stmt data
        w))
        (sampler oracleRoles protocol₁ (prefixDraw oracleRoles protocol₁ protocol₂ draw))
      let mid ← simulateQ QueryImpl.verifierWithCoins (R₁.verifier.decideOn stmt data o.1)
      let r ← Interaction.TwoParty.Lens.run _
        (Generic.Prover.simulate toFull
          ((R₂ (Generic.Transcript.path o.1)).prover o.2.1.1.1 o.2.1.1.2 o.2.1.2))
        (sampler oracleRoles _ (suffixDraw oracleRoles protocol₁ protocol₂ draw
          (Generic.Transcript.path
          o.1)))
      let v ← simulateQ QueryImpl.verifierWithCoins
        ((R₂ (Generic.Transcript.path o.1)).verifier.decideOnAccept
        (mid.map fun t => (t, R₁.verifier.outputOn stmt data o.1)) r.1)
      pure ⟨Generic.Transcript.append protocol₁ protocol₂ o.1 r.1, splitOut.ofAppend Out o.1 r.1
        r.2.1,
        v.map (sigmaCast (fun path q => OracleVerifier.Output (U path) (outputOracles path) q)
          (Generic.Transcript.paths_eq_split_append o.1 r.1))⟩) := by
  intro full toFull draw
  simp only [OracleReduction.appendBoundaryRun, OracleReduction.runOutcome,
    OracleVerifier.runWithCoins_eq_decideOn, OracleVerifier.runOnAccept,
    simulateQ_bind, simulateQ_pure, bind_assoc, simulateQ_run_simulate_sampler,
    stageQueries_prover, stageQueries_challenge, stageQueries_verifier,
    LawfulMonad.pure_bind]
  rfl

/-- An appended oracle run whose prefix decision makes no ambient query may take that decision
at the boundary: the two runs are equal. -/
theorem OracleReduction.appendBoundaryRun_eq_of_pure
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtOut middle
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c))
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) (StmtOut path) (middle path) (W₂ path) (U path)
        (outputOracles path) (Out path))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (stmt : StmtIn) (data : inputOracles.Data) (w : WitIn (stmt, data))
    (hpure : ∀ path v d, ∃ r, R₁.verifier.decideWith stmt path v d = pure r) :
    (R₁.append R₂ compatible).runOutcome stmt data w = R₁.appendBoundaryRun R₂ stmt data w := by
  rw [OracleReduction.append_runOutcome_eq_onAccept, OracleReduction.appendBoundaryRun_eq]
  refine bind_congr fun o => ?_
  obtain ⟨r, hr⟩ := hpure (Generic.Transcript.path o.1) (toView protocol₁ o.1) (data, oracleMessages
    protocol₁ o.1)
  have hr' : R₁.verifier.decideOn stmt data o.1 = pure r := hr
  rw [hr', simulateQ_pure]
  rw [LawfulMonad.pure_bind]
  refine bind_congr fun x => ?_
  rw [LawfulMonad.pure_bind]

/-- With a stateless ambient implementation an appended oracle run may take the prefix decision
at the boundary: the two experiments are equal in distribution. -/
theorem OracleReduction.appendBoundaryRun_evalDistEq_of_stateless
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtOut middle
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c))
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) (StmtOut path) (middle path) (W₂ path) (U path)
        (outputOracles path) (Out path))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (stmt : StmtIn) (data : inputOracles.Data) (w : WitIn (stmt, data))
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
  {StmtIn : Type} {WitIn : StmtIn × inputOracles.Data → Type} {StmtOut : Path protocol₁ → Type}
  {middle : Path protocol₁ → OracleBundle}
  {W₂ : (path : Path protocol₁) → StmtOut path × (middle path).Data → Type}
  {U : (path : Path protocol₁) → Path (protocol₂ path) → Type}
  {outputOracles : (path : Path protocol₁) → Path (protocol₂ path) → OracleBundle}
  {Out : (path : Path protocol₁) → Generic.Transcript oracleRoles (protocol₂ path) → Type}

/-- Completeness of an appended oracle reduction, with error `ε₁ + ε₂`. This is
`Reduction.append_completeness` for oracle reductions. Claims carry their oracle data: the prefix
prover hands over a claim `c`, an intermediate statement with its oracle data, and a witness
`w : W₂ path c`. The relation `mid` judges claims, and `outputRelation path` judges the suffix
output claims.

* `hglue`: on an honest prefix outcome, which hands over `⟨c, w⟩` and is accepted with `c`, the
  intermediate witness read from it converts back to `w` under `witness₂`.
* `hreorder`: taking the prefix decision at the boundary
  (`OracleReduction.appendBoundaryRun`) leaves the distribution of the experiment unchanged.
  `OracleReduction.append_completeness_of_pure` and
  `OracleReduction.append_completeness_of_stateless` discharge it.

The certificate `compatible` does not appear in the hypotheses. On an accepted run the composed
output data is the suffix output data (`OracleReduction.append_runOutcome_eq_onAccept`). -/
theorem OracleReduction.append_completeness
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtOut middle
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c))
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) (StmtOut path) (middle path) (W₂ path) (U path)
        (outputOracles path) (Out path))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec oracleRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : Relation (StmtIn × inputOracles.Data))
    (mid : Relation.Family (Path protocol₁) (OracleVerifier.Output StmtOut middle))
    (output : (path : Path protocol₁) →
      Relation.Family (Path (protocol₂ path)) (OracleVerifier.Output (U path) (outputOracles
        path)))
    (readWitness₁ : ∀ obs : Outcome oracleRoles protocol₁
        (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c)
        (OracleVerifier.Output StmtOut middle),
      ∀ c, obs.2.2 = some c → Option ((mid (Generic.Transcript.path obs.1)).Witness c))
    (readStatement : ∀ path tr, Out path tr → Option (OracleVerifier.Output (U path) (outputOracles
      path) tr.path))
    (readWitness : ∀ path, ∀ obs : Outcome oracleRoles (protocol₂ path) (Out path)
        (OracleVerifier.Output (U path) (outputOracles path)), ∀ t,
      obs.2.2 = some t → Option ((output path (Generic.Transcript.path obs.1)).Witness t))
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (witness₂ : ∀ path c, (mid path).Witness c → W₂ path c) {ε₁ ε₂ : ℝ≥0∞}
    (hreorder : ∀ stmt w, inputRelation.rel stmt w →
      (world.prod (.ofStateless challenges)).experiment
          ((R₁.append R₂ compatible).runOutcome stmt.1 stmt.2 (witness stmt w)) =ᵈ
        (world.prod (.ofStateless challenges)).experiment
          (R₁.appendBoundaryRun R₂ stmt.1 stmt.2 (witness stmt w)))
    (hglue : ∀ tr c w decoded, readWitness₁ ⟨tr, ⟨c, w⟩, some c⟩ c rfl = some decoded →
      (mid (Generic.Transcript.path tr)).rel c decoded → witness₂ _ c decoded = w)
    (h₁ : R₁.completeness
      (world.prod (.ofStateless ⟨prefixDraw oracleRoles protocol₁ protocol₂ challenges⟩))
        inputRelation mid
      (fun _ o => some o.1) readWitness₁ witness ε₁)
    (h₂ : ∀ path state, (R₂ path).completeness
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw oracleRoles protocol₁ protocol₂ challenges path⟩))
      (mid path) (output path) (readStatement path) (readWitness path) (witness₂ path) ε₂) :
    (R₁.append R₂ compatible).completeness
      (world.prod (.ofStateless challenges)) inputRelation (splitRelation output)
      (splitReadStatement readStatement) (splitReadWitness output readWitness) witness
      (ε₁ + ε₂) := by
  let : MeasurableSpace (Outcome oracleRoles (protocol₁.append protocol₂) (splitOut Out)
    (splitFamily fun path q => OracleVerifier.Output (U path) (outputOracles path) q)) := ⊤
  intro stmt w hrel
  change 1 - (ε₁ + ε₂) ≤ 𝒟[(world.prod (.ofStateless challenges)).experiment
    ((R₁.append R₂ compatible).runOutcome stmt.1 stmt.2 (witness stmt w))] _
  rw [← prEvent_eq_evalDist_of_discrete, (hreorder stmt w hrel).prEvent_eq,
    OracleReduction.appendBoundaryRun, StatefulOracle.experiment, simulateQ_bind, runGame_bind,
    stageQueries_prefixDraw, simulateQ_simulateQ_prefixQueries]
  refine (ENNReal.one_sub_add_le_mul ε₁ ε₂).trans
    (mul_le_prEvent_bind_of_forall _ _ (fun b => (OutputJudgement.ofOutcome mid
      (fun _ o => some o.1) readWitness₁).honest b.1) _ ?_ ?_)
  · let : MeasurableSpace (Outcome oracleRoles protocol₁
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c)
      (OracleVerifier.Output StmtOut middle)) := ⊤
    have h := h₁ stmt w hrel
    change 1 - ε₁ ≤ 𝒟[(world.prod (.ofStateless ⟨prefixDraw oracleRoles protocol₁ protocol₂
      challenges⟩)).experiment
      (R₁.runOutcome stmt.1 stmt.2 (witness stmt w))] _ at h
    rw [← prEvent_eq_evalDist_of_discrete,
      StatefulOracle.experiment_eq_map_experimentWithState, prEvent_map] at h
    exact h
  · rintro ⟨⟨tr₁, ⟨c, w'⟩, verdict⟩, state⟩ hb
    change ∃ c' : OracleVerifier.Output StmtOut middle (Generic.Transcript.path tr₁),
      ∃ hv : verdict = some c', some c = some c' ∧
      ∃ decoded, readWitness₁ ⟨tr₁, ⟨c, w'⟩, verdict⟩ c' hv = some decoded ∧
        (mid (Generic.Transcript.path tr₁)).rel c' decoded
      at hb
    simp only [Option.some.injEq] at hb
    obtain ⟨c', rfl, rfl, decoded, hread, hr⟩ := hb
    have hw := hglue tr₁ c w' decoded hread hr
    dsimp only
    rw [LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run'_map', prEvent_map,
      stageQueries_suffixDraw, simulateQ_simulateQ_suffixQueries]
    erw [run'_simulateQ_prod_ofStateless, OracleVerifier.runOnAccept_some]
    have h := (h₂ (Generic.Transcript.path tr₁) state.1) c _ hr
    let : MeasurableSpace (Outcome oracleRoles (protocol₂ (Generic.Transcript.path tr₁)) (Out _)
      (OracleVerifier.Output (U _) (outputOracles _))) := ⊤
    change 1 - ε₂ ≤ 𝒟[(({ world with init := pure state.1 }).prod
        (.ofStateless ⟨suffixDraw oracleRoles protocol₁ protocol₂ challenges
          (Generic.Transcript.path
          tr₁)⟩)).experiment
      ((R₂ (Generic.Transcript.path tr₁)).runOutcome c.1 c.2 (witness₂ _ c _))] _ at h
    rw [← prEvent_eq_evalDist_of_discrete, hw] at h
    refine h.trans (le_of_eq (prEvent_congr _ _ _ fun r => ?_))
    rcases r with ⟨tr₂, out, v⟩
    exact (splitJudgement_honest_append (U := fun path q => OracleVerifier.Output (U path)
      (outputOracles path) q)
      output readStatement readWitness tr₁ tr₂ out v).symm

/-- Completeness of an appended oracle reduction whose prefix decision makes no ambient query. -/
theorem OracleReduction.append_completeness_of_pure
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtOut middle
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c))
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) (StmtOut path) (middle path) (W₂ path) (U path)
        (outputOracles path) (Out path))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec oracleRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : Relation (StmtIn × inputOracles.Data))
    (mid : Relation.Family (Path protocol₁) (OracleVerifier.Output StmtOut middle))
    (output : (path : Path protocol₁) →
      Relation.Family (Path (protocol₂ path)) (OracleVerifier.Output (U path) (outputOracles
        path)))
    (readWitness₁ : ∀ obs : Outcome oracleRoles protocol₁
        (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c)
        (OracleVerifier.Output StmtOut middle),
      ∀ c, obs.2.2 = some c → Option ((mid (Generic.Transcript.path obs.1)).Witness c))
    (readStatement : ∀ path tr, Out path tr → Option (OracleVerifier.Output (U path) (outputOracles
      path) tr.path))
    (readWitness : ∀ path, ∀ obs : Outcome oracleRoles (protocol₂ path) (Out path)
        (OracleVerifier.Output (U path) (outputOracles path)), ∀ t,
      obs.2.2 = some t → Option ((output path (Generic.Transcript.path obs.1)).Witness t))
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (witness₂ : ∀ path c, (mid path).Witness c → W₂ path c) {ε₁ ε₂ : ℝ≥0∞}
    (hpure : ∀ stmt path v d, ∃ r, R₁.verifier.decideWith stmt path v d = pure r)
    (hglue : ∀ tr c w decoded, readWitness₁ ⟨tr, ⟨c, w⟩, some c⟩ c rfl = some decoded →
      (mid (Generic.Transcript.path tr)).rel c decoded → witness₂ _ c decoded = w)
    (h₁ : R₁.completeness
      (world.prod (.ofStateless ⟨prefixDraw oracleRoles protocol₁ protocol₂ challenges⟩))
        inputRelation mid
      (fun _ o => some o.1) readWitness₁ witness ε₁)
    (h₂ : ∀ path state, (R₂ path).completeness
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw oracleRoles protocol₁ protocol₂ challenges path⟩))
      (mid path) (output path) (readStatement path) (readWitness path) (witness₂ path) ε₂) :
    (R₁.append R₂ compatible).completeness
      (world.prod (.ofStateless challenges)) inputRelation (splitRelation output)
      (splitReadStatement readStatement) (splitReadWitness output readWitness) witness
      (ε₁ + ε₂) :=
  OracleReduction.append_completeness R₁ R₂ compatible world challenges inputRelation mid output
    readWitness₁ readStatement readWitness witness witness₂
    (fun stmt _ _ => OracleReduction.appendBoundaryRun_eq_of_pure R₁ R₂ compatible stmt.1
      stmt.2 _ (hpure stmt.1) ▸ .refl _)
    hglue h₁ h₂

/-- Completeness of an appended oracle reduction under a stateless ambient implementation. -/
theorem OracleReduction.append_completeness_of_stateless
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtOut middle
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c))
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) (StmtOut path) (middle path) (W₂ path) (U path)
        (outputOracles path) (Out path))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec oracleRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : Relation (StmtIn × inputOracles.Data))
    (mid : Relation.Family (Path protocol₁) (OracleVerifier.Output StmtOut middle))
    (output : (path : Path protocol₁) →
      Relation.Family (Path (protocol₂ path)) (OracleVerifier.Output (U path) (outputOracles
        path)))
    (readWitness₁ : ∀ obs : Outcome oracleRoles protocol₁
        (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c)
        (OracleVerifier.Output StmtOut middle),
      ∀ c, obs.2.2 = some c → Option ((mid (Generic.Transcript.path obs.1)).Witness c))
    (readStatement : ∀ path tr, Out path tr → Option (OracleVerifier.Output (U path) (outputOracles
      path) tr.path))
    (readWitness : ∀ path, ∀ obs : Outcome oracleRoles (protocol₂ path) (Out path)
        (OracleVerifier.Output (U path) (outputOracles path)), ∀ t,
      obs.2.2 = some t → Option ((output path (Generic.Transcript.path obs.1)).Witness t))
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (witness₂ : ∀ path c, (mid path).Witness c → W₂ path c) {ε₁ ε₂ : ℝ≥0∞}
    (hglue : ∀ tr c w decoded, readWitness₁ ⟨tr, ⟨c, w⟩, some c⟩ c rfl = some decoded →
      (mid (Generic.Transcript.path tr)).rel c decoded → witness₂ _ c decoded = w)
    (h₁ : R₁.completeness
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod
        (.ofStateless ⟨prefixDraw oracleRoles protocol₁ protocol₂ challenges⟩)) inputRelation mid
          (fun _ o => o.1)
          readWitness₁ witness ε₁)
    (h₂ : ∀ path state, (R₂ path).completeness
      ((StatefulOracle.mk σ (pure state) (g.liftTarget _)).prod
        (.ofStateless ⟨suffixDraw oracleRoles protocol₁ protocol₂ challenges path⟩))
      (mid path) (output path) (readStatement path) (readWitness path) (witness₂ path) ε₂) :
    (R₁.append R₂ compatible).completeness
      ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless challenges))
      inputRelation (splitRelation output) (splitReadStatement readStatement)
      (splitReadWitness output readWitness) witness (ε₁ + ε₂) :=
  OracleReduction.append_completeness R₁ R₂ compatible ⟨σ, init, g.liftTarget (StateT σ ProbComp)⟩
    challenges inputRelation mid output
    readWitness₁ readStatement readWitness witness witness₂
    (fun stmt _ _ => OracleReduction.appendBoundaryRun_evalDistEq_of_stateless R₁ R₂ compatible
      stmt.1 stmt.2 _ init g challenges)
    hglue h₁ h₂

/-- Perfect completeness of an appended oracle reduction, under the same glue and
decision-order hypotheses as `OracleReduction.append_completeness`. -/
theorem OracleReduction.append_perfectCompleteness
    (R₁ : OracleReduction ambient protocol₁ StmtIn inputOracles WitIn StmtOut middle
      (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c))
    (R₂ : (path : Path protocol₁) →
      OracleReduction ambient (protocol₂ path) (StmtOut path) (middle path) (W₂ path) (U path)
        (outputOracles path) (Out path))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
    (world : StatefulOracle unifSpec ambient)
    (challenges : QueryImpl (challengeSpec oracleRoles (protocol₁.append protocol₂)) ProbComp)
    (inputRelation : Relation (StmtIn × inputOracles.Data))
    (mid : Relation.Family (Path protocol₁) (OracleVerifier.Output StmtOut middle))
    (output : (path : Path protocol₁) →
      Relation.Family (Path (protocol₂ path)) (OracleVerifier.Output (U path) (outputOracles
        path)))
    (readWitness₁ : ∀ obs : Outcome oracleRoles protocol₁
        (fun tr => (c : OracleVerifier.Output StmtOut middle tr.path) × W₂ tr.path c)
        (OracleVerifier.Output StmtOut middle),
      ∀ c, obs.2.2 = some c → Option ((mid (Generic.Transcript.path obs.1)).Witness c))
    (readStatement : ∀ path tr, Out path tr → Option (OracleVerifier.Output (U path) (outputOracles
      path) tr.path))
    (readWitness : ∀ path, ∀ obs : Outcome oracleRoles (protocol₂ path) (Out path)
        (OracleVerifier.Output (U path) (outputOracles path)), ∀ t,
      obs.2.2 = some t → Option ((output path (Generic.Transcript.path obs.1)).Witness t))
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (witness₂ : ∀ path c, (mid path).Witness c → W₂ path c)
    (hreorder : ∀ stmt w, inputRelation.rel stmt w →
      (world.prod (.ofStateless challenges)).experiment
          ((R₁.append R₂ compatible).runOutcome stmt.1 stmt.2 (witness stmt w)) =ᵈ
        (world.prod (.ofStateless challenges)).experiment
          (R₁.appendBoundaryRun R₂ stmt.1 stmt.2 (witness stmt w)))
    (hglue : ∀ tr c w decoded, readWitness₁ ⟨tr, ⟨c, w⟩, some c⟩ c rfl = some decoded →
      (mid (Generic.Transcript.path tr)).rel c decoded → witness₂ _ c decoded = w)
    (h₁ : R₁.completeness
      (world.prod (.ofStateless ⟨prefixDraw oracleRoles protocol₁ protocol₂ challenges⟩))
        inputRelation mid
      (fun _ o => some o.1) readWitness₁ witness 0)
    (h₂ : ∀ path state, (R₂ path).completeness
      (({ world with init := pure state }).prod
        (.ofStateless ⟨suffixDraw oracleRoles protocol₁ protocol₂ challenges path⟩))
      (mid path) (output path) (readStatement path) (readWitness path) (witness₂ path) 0) :
    (R₁.append R₂ compatible).completeness
      (world.prod (.ofStateless challenges)) inputRelation (splitRelation output)
      (splitReadStatement readStatement) (splitReadWitness output readWitness) witness
      0 := by
  simpa only [add_zero] using OracleReduction.append_completeness R₁ R₂ compatible world
    challenges inputRelation mid output readWitness₁ readStatement readWitness witness witness₂
      hreorder
    hglue h₁ h₂

end oracleCompleteness

end Interactive
