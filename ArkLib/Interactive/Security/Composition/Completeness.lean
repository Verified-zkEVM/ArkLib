/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition.Reduction
public import ArkLib.Interactive.Security.Completeness
public import ArkLib.Interactive.Security.Composition.Soundness

/-!
# Completeness of appended reductions

`Reduction.append_completeness` proves that `R₁.append R₂` is complete with error `ε₁ + ε₂`
when `R₁` is complete with error `ε₁` and every `R₂ p` is complete with error `ε₂`.

* **Relations.** `R₁` is complete from the input relation to an intermediate relation family
  `mid`, and `R₂ p` from `mid p` to an output relation family `output p`. The composition is
  complete from the input relation to `splitRelation output`, the suffix relation at the split
  path.
* **Reading the outputs.** The composed judgement reads the prover's output statement and the
  output witness with the suffix's readers, at the split transcript (`splitReadStatement`,
  `splitReadWitness`). On an appended run this judgement holds exactly when the suffix's holds
  (`splitJudgement_honest_append`).
* **Glue.** The prefix prover hands over a statement `t` and a witness `w : W₂ p t`, and the
  suffix prover starts from them. Completeness of `R₂ p` concerns the suffix prover on the witness
  `witness₂ p t w'` built from an intermediate witness `w'` in `mid p`. The hypothesis `hglue`
  says that on an honest prefix outcome these agree: the witness read from that outcome converts
  back to the handed-over witness.
* **Decision order.** A run of `R₁.append R₂` decides only after both interactions. The prefix
  decision therefore sees the ambient state after the suffix interaction. `R₁`'s completeness speaks
  about the prefix decision right after the prefix interaction. The hypothesis `hreorder` says
  that taking the prefix decision at the boundary (`Reduction.appendBoundaryRun`) leaves the law
  of the experiment unchanged. It holds when the prefix decision makes no ambient query
  (`Reduction.append_completeness_of_pure`) and when the ambient implementation keeps no state
  (`Reduction.append_completeness_of_stateless`). Without it the conclusion can fail: a suffix
  prover that advances a stateful counter oracle can make the prefix decision reject.

The errors add as in the legacy `Reduction.append_completeness`: the composed run is honest when
both halves are, and `1 - (ε₁ + ε₂) ≤ (1 - ε₁) (1 - ε₂)`.

`OracleReduction.append_completeness` is the same theorem for oracle reductions, with the same
error, glue and decision-order hypotheses. Claims carry their oracle data: `mid` judges an
intermediate statement together with its oracle data, and `output p` judges a suffix output
statement together with its output data. The oracle boundary run
(`OracleReduction.appendBoundaryRun`) outputs the suffix output data of an accepted run. The
composed run outputs the data given by the certificate `compatible`, which agrees with the
suffix output data on accepted runs (`OracleReduction.append_runOutcome_eq_onAccept`). The
theorem therefore needs no hypothesis on `compatible`.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

/-! ## Judging appended outcomes -/

section judgement

/-- A witness reader for a value at the index `y`, built from a reader at an equal index `x`. -/
def pairWitness {A : Type} {B : A → Type} {F : (a : A) → B a → Type}
    (R : (a : A) → (b : B a) → PromiseRelation (F a b)) {x y : (a : A) × B a} (h : x = y)
    (v : Option (F y.1 y.2))
    (read : ∀ t, v.map (sigmaCast F h.symm) = some t → (R x.1 x.2).Witness t) :
    ∀ t, v = some t → (R y.1 y.2).Witness t := by
  subst h
  exact fun t ht => read t (by rw [ht]; rfl)

/-- The honest event read through `pairWitness` is the honest event at the original index. -/
theorem pairWitness_honest_iff {A : Type} {B : A → Type} {F : (a : A) → B a → Type}
    (R : (a : A) → (b : B a) → PromiseRelation (F a b)) {x y : (a : A) × B a} (h : x = y)
    (v : Option (F y.1 y.2)) (stmt : F x.1 x.2)
    (read : ∀ t, v.map (sigmaCast F h.symm) = some t → (R x.1 x.2).Witness t) :
    (∃ t, ∃ hv : v = some t, sigmaCast F h stmt = t ∧
        (R y.1 y.2).rel t (pairWitness R h v read t hv)) ↔
      (∃ t, ∃ hv : v.map (sigmaCast F h.symm) = some t, stmt = t ∧
        (R x.1 x.2).rel t (read t hv)) := by
  subst h
  cases v with
  | none => simp
  | some a =>
    constructor
    · rintro ⟨t, hv, hs, hr⟩
      cases hv
      exact ⟨a, rfl, hs, hr⟩
    · rintro ⟨t, hv, hs, hr⟩
      cases hv
      exact ⟨a, rfl, hs, hr⟩

variable {P : PFunctor.{uA, 0}} {l : PFunctor.Lens P rolePoly0}
  {s₁ : FreeM P Unit} {s₂ : Path s₁ → FreeM P Unit}
  {U : (p : Path s₁) → Path (s₂ p) → Type}
  {Out : (p : Path s₁) → Transcript l (s₂ p) → Type}

/-- The paths of the split of a transcript are the split of its path. This restates
`project_split` without its `let`. -/
theorem Transcript.split_paths_eq (tr : Transcript l (s₁.append s₂)) :
    (⟨(Transcript.split s₁ s₂ tr).1.path, (Transcript.split s₁ s₂ tr).2.path⟩ :
      (p : Path s₁) × Path (s₂ p)) = Path.split s₁ s₂ tr.path :=
  project_split l s₁ s₂ tr

/-- The output relation of an appended protocol: the suffix relation at the split path. -/
abbrev splitRelation (output : (p : Path s₁) → PromiseRelation.Family (Path (s₂ p)) (U p)) :
    PromiseRelation.Family (Path (s₁.append s₂)) (splitFamily U) :=
  fun q => output (Path.split s₁ s₂ q).1 (Path.split s₁ s₂ q).2

/-- The suffix outcome inside an outcome of an appended protocol: the suffix part of the
transcript, the prover output and the verdict transported to the paths of the split transcript. -/
def suffixOutcome (obs : Outcome l (s₁.append s₂) (splitOut Out) (splitFamily U)) :
    Outcome l (s₂ (Transcript.split s₁ s₂ obs.1).1.path) (Out _) (U _) :=
  ⟨(Transcript.split s₁ s₂ obs.1).2, obs.2.1,
    obs.2.2.map (sigmaCast U (Transcript.split_paths_eq obs.1).symm)⟩

/-- Read the prover's output statement of an appended protocol with the suffix's reader at the
split transcript. -/
def splitReadStatement (readStatement : ∀ p tr, Out p tr → U p tr.path)
    (tr : Transcript l (s₁.append s₂)) (out : splitOut Out tr) : splitFamily U tr.path :=
  sigmaCast U (Transcript.split_paths_eq tr) (readStatement _ _ out)

/-- Read the output witness of an appended protocol with the suffix's reader on the suffix
outcome. -/
def splitReadWitness (output : (p : Path s₁) → PromiseRelation.Family (Path (s₂ p)) (U p))
    (readWitness : ∀ p, ∀ obs : Outcome l (s₂ p) (Out p) (U p), ∀ t,
      obs.2.2 = some t → (output p (Transcript.path obs.1)).Witness t)
    (obs : Outcome l (s₁.append s₂) (splitOut Out) (splitFamily U)) (t : splitFamily U obs.1.path)
    (h : obs.2.2 = some t) : (splitRelation output obs.1.path).Witness t :=
  pairWitness (F := U) output (Transcript.split_paths_eq obs.1) obs.2.2
    (fun t ht => readWitness _ (suffixOutcome obs) t ht) t h

variable (output : (p : Path s₁) → PromiseRelation.Family (Path (s₂ p)) (U p))
  (readStatement : ∀ p tr, Out p tr → U p tr.path)
  (readWitness : ∀ p, ∀ obs : Outcome l (s₂ p) (Out p) (U p), ∀ t,
    obs.2.2 = some t → (output p (Transcript.path obs.1)).Witness t)

/-- An outcome of an appended protocol is honest exactly when its suffix outcome is honest for
the suffix judgement. -/
theorem splitJudgement_honest_iff
    (obs : Outcome l (s₁.append s₂) (splitOut Out) (splitFamily U)) :
    (OutputJudgement.ofOutcome (splitRelation output) (splitReadStatement readStatement)
        (splitReadWitness output readWitness)).honest obs ↔
      (OutputJudgement.ofOutcome (output _) (readStatement _) (readWitness _)).honest
        (suffixOutcome obs) :=
  pairWitness_honest_iff (F := U) output (Transcript.split_paths_eq obs.1) obs.2.2
    (readStatement _ _ obs.2.1) _

/-- The suffix honest event respects equal paths, transcripts, outputs and verdicts. -/
theorem suffixHonest_congr {p p' : Path s₁} {tr : Transcript l (s₂ p)}
    {tr' : Transcript l (s₂ p')} {out : Out p tr} {out' : Out p' tr'}
    {v : Option (U p tr.path)} {v' : Option (U p' tr'.path)}
    (htr : (⟨p, tr⟩ : (p : Path s₁) × Transcript l (s₂ p)) = ⟨p', tr'⟩) (hout : HEq out out')
    (hv : HEq v v') :
    (OutputJudgement.ofOutcome (output p) (readStatement p) (readWitness p)).honest
        ⟨tr, out, v⟩ ↔
      (OutputJudgement.ofOutcome (output p') (readStatement p') (readWitness p')).honest
        ⟨tr', out', v'⟩ := by
  cases htr
  cases hout
  cases hv
  rfl

/-- On an appended run, the composed honest event is the suffix honest event on the suffix
part. -/
theorem splitJudgement_honest_append (tr₁ : Transcript l s₁)
    (tr₂ : Transcript l (s₂ tr₁.path)) (out : Out tr₁.path tr₂) (v : Option (U tr₁.path tr₂.path)) :
    (OutputJudgement.ofOutcome (splitRelation output) (splitReadStatement readStatement)
        (splitReadWitness output readWitness)).honest
        ⟨Transcript.append s₁ s₂ tr₁ tr₂, splitOut.ofAppend Out tr₁ tr₂ out,
          v.map (sigmaCast U (Transcript.paths_eq_split_append tr₁ tr₂))⟩ ↔
      (OutputJudgement.ofOutcome (output tr₁.path) (readStatement tr₁.path)
        (readWitness tr₁.path)).honest ⟨tr₂, out, v⟩ := by
  rw [splitJudgement_honest_iff]
  refine suffixHonest_congr output readStatement readWitness ?_
    (splitOut.ofAppend_heq Out tr₁ tr₂ out) ?_
  · exact congrArg (fun z : (t : Transcript l s₁) × Transcript l (s₂ t.path) =>
      (⟨z.1.path, z.2⟩ : (p : Path s₁) × Transcript l (s₂ p)))
      (Transcript.split_append s₁ s₂ tr₁ tr₂)
  · exact (option_map_sigmaCast_heq _ _ _).trans (option_map_sigmaCast_heq _ _ _)

end judgement

/-- Two completeness errors add: `1 - (ε₁ + ε₂) ≤ (1 - ε₁) (1 - ε₂)`. -/
theorem ENNReal.one_sub_add_le_mul (ε₁ ε₂ : ℝ≥0∞) : 1 - (ε₁ + ε₂) ≤ (1 - ε₁) * (1 - ε₂) := by
  have hfin : 1 - ε₁ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [ENNReal.mul_sub (fun _ _ => hfin), mul_one, tsub_add_eq_tsub_tsub]
  exact tsub_le_tsub_left (mul_le_of_le_one_left' tsub_le_self) _

/-! ## The prefix decision at the boundary -/

section boundary

variable {ι σ : Type} {ambient : OracleSpec ι} {s₁ : Protocol} {s₂ : Path s₁ → Protocol}
  {S : Type} {W : S → Type} {T : Path s₁ → Type} {W₂ : (p : Path s₁) → T p → Type}
  {U : (p : Path s₁) → Path (s₂ p) → Type}
  {Out : (p : Path s₁) → Transcript plainSig (s₂ p) → Type}

/-- The run of `R₁.append R₂` with the prefix decision taken at the boundary: the standalone run
of `R₁`, then the standalone run of `(R₂ p).verifier.onAccept` on the prefix verdict against the
handed-over suffix prover. After a rejected prefix the suffix still interacts and then rejects.
Queries go to the run interface of the appended protocol. -/
def Reduction.appendBoundaryRun
    (R₁ : Reduction ambient s₁ S W T (fun tr => (t : T tr.path) × W₂ tr.path t))
    (R₂ : (p : Path s₁) → Reduction ambient (s₂ p) (T p) (W₂ p) (U p) (Out p))
    (stmt : S) (w : W stmt) :
    OracleComp (ambient + challengeSpec plainSig (s₁.append s₂))
      (Outcome plainSig (s₁.append s₂) (splitOut Out) (splitFamily U)) := do
  let o ← simulateQ (prefixQueries s₁ s₂) (R₁.runOutcome stmt w)
  let r ← simulateQ (suffixQueries s₁ s₂ (Transcript.path o.1))
    ((R₂ (Transcript.path o.1)).verifier.onAccept.run o.2.2
      ((R₂ (Transcript.path o.1)).prover o.2.1.1 o.2.1.2))
  pure ⟨Transcript.append s₁ s₂ o.1 r.1, splitOut.ofAppend Out o.1 r.1 r.2.1,
    r.2.2.map (sigmaCast U (Transcript.paths_eq_split_append o.1 r.1))⟩

/-- The boundary run is the prefix interaction, the prefix decision, the suffix interaction
against the handed-over suffix prover, and the suffix decision after acceptance. -/
theorem Reduction.appendBoundaryRun_eq
    (R₁ : Reduction ambient s₁ S W T (fun tr => (t : T tr.path) × W₂ tr.path t))
    (R₂ : (p : Path s₁) → Reduction ambient (s₂ p) (T p) (W₂ p) (U p) (Out p))
    (stmt : S) (w : W stmt) :
    let full := ambient + challengeSpec plainSig (s₁.append s₂)
    let toFull : QueryImpl ambient (OracleComp full) := ⟨fun q => liftM (full.query (.inl q))⟩
    let draw : (c : ChallengeNode plainSig (s₁.append s₂)) →
        OracleComp full (challengeSpec plainSig (s₁.append s₂) c) :=
      fun c => liftM (full.query (.inr c))
    R₁.appendBoundaryRun R₂ stmt w = (do
      let o ← Interaction.TwoParty.Lens.run s₁ (Prover.simulate toFull (R₁.prover stmt w))
        (sampler plainSig s₁ (prefixDraw plainSig s₁ s₂ draw))
      let mid ← liftComp (R₁.verifier.decide stmt (Transcript.path o.1)
        (toPlainView s₁ o.1)).run full
      let r ← Interaction.TwoParty.Lens.run _
        (Prover.simulate toFull ((R₂ (Transcript.path o.1)).prover o.2.1.1 o.2.1.2))
        (sampler plainSig _ (suffixDraw plainSig s₁ s₂ draw (Transcript.path o.1)))
      let v ← liftComp ((R₂ (Transcript.path o.1)).verifier.onAccept.decide mid
        (Transcript.path r.1) (toPlainView _ r.1)).run full
      pure ⟨Transcript.append s₁ s₂ o.1 r.1, splitOut.ofAppend Out o.1 r.1 r.2.1,
        v.map (sigmaCast U (Transcript.paths_eq_split_append o.1 r.1))⟩) := by
  intro full toFull draw
  have routeAmbient (t : Protocol) :
      QueryImpl.ofLift ambient (OracleComp (ambient + challengeSpec plainSig t)) =
        ⟨fun q => liftM ((ambient + challengeSpec plainSig t).query (.inl q))⟩ := rfl
  have routeChallenge (t : Protocol) :
      QueryImpl.ofLift (challengeSpec plainSig t)
          (OracleComp (ambient + challengeSpec plainSig t)) =
        ⟨fun c => liftM ((ambient + challengeSpec plainSig t).query (.inr c))⟩ := rfl
  simp only [Reduction.appendBoundaryRun, Reduction.runOutcome, Verifier.run, routeAmbient,
    routeChallenge, simulateQ_bind, simulateQ_pure, bind_assoc]
  unfold prefixQueries suffixQueries QueryImpl.restrictLeft QueryImpl.restrictRight
  simp only [QueryImpl.id'_apply]
  rw [simulateQ_run_simulate_sampler]
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
    QueryImpl.simulateQ_add_liftComp_left]
  refine bind_congr fun o => ?_
  refine bind_congr fun mid => ?_
  rw [LawfulMonad.pure_bind]
  rw [simulateQ_run_simulate_sampler]
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  refine bind_congr fun r => ?_
  refine bind_congr fun v => ?_
  rw [LawfulMonad.pure_bind]

/-- A prefix decision without ambient queries may be taken at the boundary: the two runs are
equal. -/
theorem Reduction.appendBoundaryRun_eq_of_pure
    (R₁ : Reduction ambient s₁ S W T (fun tr => (t : T tr.path) × W₂ tr.path t))
    (R₂ : (p : Path s₁) → Reduction ambient (s₂ p) (T p) (W₂ p) (U p) (Out p))
    (stmt : S) (w : W stmt)
    (hpure : ∀ p v, ∃ r, (R₁.verifier.decide stmt p v).run = pure r) :
    (R₁.append R₂).runOutcome stmt w = R₁.appendBoundaryRun R₂ stmt w := by
  rw [Reduction.append_runOutcome, Reduction.appendBoundaryRun_eq]
  refine bind_congr fun o => ?_
  obtain ⟨r, hr⟩ := hpure (Transcript.path o.1) (toPlainView s₁ o.1)
  rw [hr, liftComp_pure]
  rw [LawfulMonad.pure_bind]
  refine bind_congr fun x => ?_
  rw [LawfulMonad.pure_bind]

/-- With a stateless ambient implementation the prefix decision may be taken at the boundary:
the two experiments are equal in distribution. -/
theorem Reduction.appendBoundaryRun_evalDistEq_of_stateless
    (R₁ : Reduction ambient s₁ S W T (fun tr => (t : T tr.path) × W₂ tr.path t))
    (R₂ : (p : Path s₁) → Reduction ambient (s₂ p) (T p) (W₂ p) (U p) (Out p))
    (stmt : S) (w : W stmt)
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec plainSig (s₁.append s₂)) ProbComp) :
    experiment init (g.liftTarget (StateT σ ProbComp)) challenges
        ((R₁.append R₂).runOutcome stmt w) =ᵈ
      experiment init (g.liftTarget (StateT σ ProbComp)) challenges
        (R₁.appendBoundaryRun R₂ stmt w) := by
  rw [Reduction.append_runOutcome, Reduction.appendBoundaryRun_eq, experiment_bind,
    experiment_bind]
  refine EvalDistEq.bind (EvalDistEq.refl _) fun b => ?_
  simp only [experimentResume, simulateQ_bind, QueryImpl.addLift_def,
    QueryImpl.simulateQ_add_liftComp_left, QueryImpl.liftTarget_self, simulateQ_liftTarget]
  have hswap : ∀ {α β γ : Type} (Y : StateT σ ProbComp β) (A : ProbComp α)
      (Z : β → α → StateT σ ProbComp γ) (state : σ),
      (Y >>= fun r => (liftM A : StateT σ ProbComp α) >>= fun a => Z r a).run' state =ᵈ
        ((liftM A : StateT σ ProbComp α) >>= fun a => Y >>= fun r => Z r a).run' state := by
    intro α β γ Y A Z state
    simp only [StateT.run'_eq, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      StateT.run_lift, bind_assoc]
    exact (EvalDistEq.bind_bind_swap (Y.run state) A
      (fun p a => (Z p.1 a).run p.2)).map Prod.fst
  exact hswap _ _ _ _

end boundary

/-! ## Completeness -/

section completeness

variable {ι σ : Type} {ambient : OracleSpec ι} {s₁ : Protocol} {s₂ : Path s₁ → Protocol}
  {S : Type} {W : S → Type} {T : Path s₁ → Type} {W₂ : (p : Path s₁) → T p → Type}
  {U : (p : Path s₁) → Path (s₂ p) → Type}
  {Out : (p : Path s₁) → Transcript plainSig (s₂ p) → Type}

/-- Completeness of an appended reduction. `R₁` is complete from `input` to the intermediate
relation `mid` with error `ε₁`, where the prover's output statement is the statement it hands
over. Every `R₂ p` is complete from `mid p` to `output p` with error `ε₂`, from every ambient
state. Then `R₁.append R₂` is complete from `input` to `splitRelation output` with error
`ε₁ + ε₂`.

Two hypotheses connect the halves.

* `hglue`: on an honest prefix outcome, which hands over `⟨t, w⟩` and is accepted with `t`, the
  intermediate witness read from it converts back to `w` under `witness₂`. The suffix prover in
  the composed run is then the one that `R₂ p`'s completeness covers.
* `hreorder`: taking the prefix decision at the boundary leaves the law of the experiment
  unchanged. `Reduction.append_completeness_of_pure` and
  `Reduction.append_completeness_of_stateless` discharge it. -/
theorem Reduction.append_completeness
    (R₁ : Reduction ambient s₁ S W T (fun tr => (t : T tr.path) × W₂ tr.path t))
    (R₂ : (p : Path s₁) → Reduction ambient (s₂ p) (T p) (W₂ p) (U p) (Out p))
    (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec plainSig (s₁.append s₂)) ProbComp)
    (input : PromiseRelation S) (mid : PromiseRelation.Family (Path s₁) T)
    (output : (p : Path s₁) → PromiseRelation.Family (Path (s₂ p)) (U p))
    (readWitness₁ : ∀ obs : Outcome plainSig s₁ (fun tr => (t : T tr.path) × W₂ tr.path t) T,
      ∀ t, obs.2.2 = some t → (mid (Transcript.path obs.1)).Witness t)
    (readStatement : ∀ p tr, Out p tr → U p tr.path)
    (readWitness : ∀ p, ∀ obs : Outcome plainSig (s₂ p) (Out p) (U p), ∀ t,
      obs.2.2 = some t → (output p (Transcript.path obs.1)).Witness t)
    (witness : ∀ stmt, input.Witness stmt → W stmt)
    (witness₂ : ∀ p t, (mid p).Witness t → W₂ p t) {ε₁ ε₂ : ℝ≥0∞}
    (hreorder : ∀ stmt w, input.rel stmt w →
      experiment init impl challenges ((R₁.append R₂).runOutcome stmt (witness stmt w)) =ᵈ
        experiment init impl challenges (R₁.appendBoundaryRun R₂ stmt (witness stmt w)))
    (hglue : ∀ tr t w, (mid (Transcript.path tr)).rel t (readWitness₁ ⟨tr, ⟨t, w⟩, some t⟩ t rfl) →
      witness₂ _ t (readWitness₁ ⟨tr, ⟨t, w⟩, some t⟩ t rfl) = w)
    (h₁ : R₁.completeness init impl ⟨prefixDraw plainSig s₁ s₂ challenges⟩ input mid
      (fun _ o => o.1) readWitness₁ witness ε₁)
    (h₂ : ∀ p state, (R₂ p).completeness (pure state) impl
      ⟨suffixDraw plainSig s₁ s₂ challenges p⟩ (mid p) (output p) (readStatement p)
      (readWitness p) (witness₂ p) ε₂) :
    (R₁.append R₂).completeness init impl challenges input (splitRelation output)
      (splitReadStatement readStatement) (splitReadWitness output readWitness) witness
      (ε₁ + ε₂) := by
  let : MeasurableSpace (Outcome plainSig (s₁.append s₂) (splitOut Out) (splitFamily U)) := ⊤
  refine ⟨MeasurableSpace.measurableSet_top, fun stmt w hrel => ?_⟩
  have hfst : ∀ {α κ : Type} {chal : OracleSpec κ} (ch : QueryImpl chal ProbComp)
      (x : OracleComp (ambient + chal) α),
      experiment init impl ch x = Prod.fst <$> experimentWithState init impl ch x := by
    intro α κ chal ch x
    simp only [experiment, experimentWithState, StateT.run'_eq, _root_.map_bind]
  change 1 - (ε₁ + ε₂) ≤ 𝒟[experiment init impl challenges
    ((R₁.append R₂).runOutcome stmt (witness stmt w))] _
  rw [← prEvent_eq_evalDist_of_discrete, (hreorder stmt w hrel).prEvent_eq,
    Reduction.appendBoundaryRun, experiment_bind,
    experimentWithState_simulateQ init impl challenges _ _
      (simulateQ_prefixQueries impl challenges)]
  refine (ENNReal.one_sub_add_le_mul ε₁ ε₂).trans
    (mul_le_prEvent_bind_of_forall _ _ (fun b => (OutputJudgement.ofOutcome mid
      (fun _ o => o.1) readWitness₁).honest b.1) _ ?_ ?_)
  · let : MeasurableSpace (Outcome plainSig s₁ (fun tr => (t : T tr.path) × W₂ tr.path t) T) := ⊤
    have h := h₁.2 stmt w hrel
    change 1 - ε₁ ≤ 𝒟[experiment init impl ⟨prefixDraw plainSig s₁ s₂ challenges⟩
      (R₁.runOutcome stmt (witness stmt w))] _ at h
    rw [← prEvent_eq_evalDist_of_discrete, hfst, prEvent_map] at h
    exact h
  · rintro ⟨⟨tr₁, ⟨t, w'⟩, verdict⟩, state⟩ hb
    change ∃ t' : T (Transcript.path tr₁), ∃ hv : verdict = some t', t = t' ∧
      (mid (Transcript.path tr₁)).rel t' (readWitness₁ ⟨tr₁, ⟨t, w'⟩, verdict⟩ t' hv) at hb
    obtain ⟨t', rfl, rfl, hr⟩ := hb
    have hw := hglue tr₁ t w' hr
    have hres : ∀ {α β : Type} (f : α → β) (x : OracleComp _ α),
        experimentResume impl challenges state (x >>= fun a => pure (f a)) =
          f <$> experimentResume impl challenges state x := by
      intro α β f x
      rw [show (x >>= fun a => pure (f a)) = f <$> x from (map_eq_bind_pure_comp _ f x).symm]
      simp only [experimentResume, simulateQ_map, StateT.run'_eq, StateT.run_map,
        Functor.map_map]
    dsimp only
    rw [hres, prEvent_map, experimentResume_simulateQ impl challenges _ _
      (simulateQ_suffixQueries impl challenges _), Verifier.onAccept_run_some]
    have h := (h₂ (Transcript.path tr₁) state).2 t _ hr
    let : MeasurableSpace (Outcome plainSig (s₂ (Transcript.path tr₁)) (Out _) (U _)) := ⊤
    change 1 - ε₂ ≤ 𝒟[experiment (pure state) impl
      ⟨suffixDraw plainSig s₁ s₂ challenges (Transcript.path tr₁)⟩
      ((R₂ (Transcript.path tr₁)).runOutcome t (witness₂ _ t _))] _ at h
    rw [← prEvent_eq_evalDist_of_discrete, hw] at h
    refine h.trans (le_of_eq (prEvent_congr _ _ _ fun r => ?_))
    rcases r with ⟨tr₂, out, v⟩
    exact (splitJudgement_honest_append output readStatement readWitness tr₁ tr₂ out v).symm

/-- Completeness of an appended reduction whose prefix decision makes no ambient query. -/
theorem Reduction.append_completeness_of_pure
    (R₁ : Reduction ambient s₁ S W T (fun tr => (t : T tr.path) × W₂ tr.path t))
    (R₂ : (p : Path s₁) → Reduction ambient (s₂ p) (T p) (W₂ p) (U p) (Out p))
    (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec plainSig (s₁.append s₂)) ProbComp)
    (input : PromiseRelation S) (mid : PromiseRelation.Family (Path s₁) T)
    (output : (p : Path s₁) → PromiseRelation.Family (Path (s₂ p)) (U p))
    (readWitness₁ : ∀ obs : Outcome plainSig s₁ (fun tr => (t : T tr.path) × W₂ tr.path t) T,
      ∀ t, obs.2.2 = some t → (mid (Transcript.path obs.1)).Witness t)
    (readStatement : ∀ p tr, Out p tr → U p tr.path)
    (readWitness : ∀ p, ∀ obs : Outcome plainSig (s₂ p) (Out p) (U p), ∀ t,
      obs.2.2 = some t → (output p (Transcript.path obs.1)).Witness t)
    (witness : ∀ stmt, input.Witness stmt → W stmt)
    (witness₂ : ∀ p t, (mid p).Witness t → W₂ p t) {ε₁ ε₂ : ℝ≥0∞}
    (hpure : ∀ stmt p v, ∃ r, (R₁.verifier.decide stmt p v).run = pure r)
    (hglue : ∀ tr t w, (mid (Transcript.path tr)).rel t (readWitness₁ ⟨tr, ⟨t, w⟩, some t⟩ t rfl) →
      witness₂ _ t (readWitness₁ ⟨tr, ⟨t, w⟩, some t⟩ t rfl) = w)
    (h₁ : R₁.completeness init impl ⟨prefixDraw plainSig s₁ s₂ challenges⟩ input mid
      (fun _ o => o.1) readWitness₁ witness ε₁)
    (h₂ : ∀ p state, (R₂ p).completeness (pure state) impl
      ⟨suffixDraw plainSig s₁ s₂ challenges p⟩ (mid p) (output p) (readStatement p)
      (readWitness p) (witness₂ p) ε₂) :
    (R₁.append R₂).completeness init impl challenges input (splitRelation output)
      (splitReadStatement readStatement) (splitReadWitness output readWitness) witness
      (ε₁ + ε₂) :=
  Reduction.append_completeness R₁ R₂ init impl challenges input mid output readWitness₁
    readStatement readWitness witness witness₂
    (fun stmt _ _ => Reduction.appendBoundaryRun_eq_of_pure R₁ R₂ stmt _ (hpure stmt) ▸ .refl _)
    hglue h₁ h₂

/-- Completeness of an appended reduction under a stateless ambient implementation. -/
theorem Reduction.append_completeness_of_stateless
    (R₁ : Reduction ambient s₁ S W T (fun tr => (t : T tr.path) × W₂ tr.path t))
    (R₂ : (p : Path s₁) → Reduction ambient (s₂ p) (T p) (W₂ p) (U p) (Out p))
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec plainSig (s₁.append s₂)) ProbComp)
    (input : PromiseRelation S) (mid : PromiseRelation.Family (Path s₁) T)
    (output : (p : Path s₁) → PromiseRelation.Family (Path (s₂ p)) (U p))
    (readWitness₁ : ∀ obs : Outcome plainSig s₁ (fun tr => (t : T tr.path) × W₂ tr.path t) T,
      ∀ t, obs.2.2 = some t → (mid (Transcript.path obs.1)).Witness t)
    (readStatement : ∀ p tr, Out p tr → U p tr.path)
    (readWitness : ∀ p, ∀ obs : Outcome plainSig (s₂ p) (Out p) (U p), ∀ t,
      obs.2.2 = some t → (output p (Transcript.path obs.1)).Witness t)
    (witness : ∀ stmt, input.Witness stmt → W stmt)
    (witness₂ : ∀ p t, (mid p).Witness t → W₂ p t) {ε₁ ε₂ : ℝ≥0∞}
    (hglue : ∀ tr t w, (mid (Transcript.path tr)).rel t (readWitness₁ ⟨tr, ⟨t, w⟩, some t⟩ t rfl) →
      witness₂ _ t (readWitness₁ ⟨tr, ⟨t, w⟩, some t⟩ t rfl) = w)
    (h₁ : R₁.completeness init (g.liftTarget (StateT σ ProbComp))
      ⟨prefixDraw plainSig s₁ s₂ challenges⟩ input mid (fun _ o => o.1) readWitness₁ witness ε₁)
    (h₂ : ∀ p state, (R₂ p).completeness (pure state) (g.liftTarget (StateT σ ProbComp))
      ⟨suffixDraw plainSig s₁ s₂ challenges p⟩ (mid p) (output p) (readStatement p)
      (readWitness p) (witness₂ p) ε₂) :
    (R₁.append R₂).completeness init (g.liftTarget (StateT σ ProbComp)) challenges input
      (splitRelation output) (splitReadStatement readStatement)
      (splitReadWitness output readWitness) witness (ε₁ + ε₂) :=
  Reduction.append_completeness R₁ R₂ init _ challenges input mid output readWitness₁
    readStatement readWitness witness witness₂
    (fun stmt _ _ => Reduction.appendBoundaryRun_evalDistEq_of_stateless R₁ R₂ stmt _ init g
      challenges)
    hglue h₁ h₂

/-- Perfect completeness of an appended reduction: two perfectly complete reductions compose to
a perfectly complete one, under the same glue and decision-order hypotheses as
`Reduction.append_completeness`. -/
theorem Reduction.append_perfectCompleteness
    (R₁ : Reduction ambient s₁ S W T (fun tr => (t : T tr.path) × W₂ tr.path t))
    (R₂ : (p : Path s₁) → Reduction ambient (s₂ p) (T p) (W₂ p) (U p) (Out p))
    (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec plainSig (s₁.append s₂)) ProbComp)
    (input : PromiseRelation S) (mid : PromiseRelation.Family (Path s₁) T)
    (output : (p : Path s₁) → PromiseRelation.Family (Path (s₂ p)) (U p))
    (readWitness₁ : ∀ obs : Outcome plainSig s₁ (fun tr => (t : T tr.path) × W₂ tr.path t) T,
      ∀ t, obs.2.2 = some t → (mid (Transcript.path obs.1)).Witness t)
    (readStatement : ∀ p tr, Out p tr → U p tr.path)
    (readWitness : ∀ p, ∀ obs : Outcome plainSig (s₂ p) (Out p) (U p), ∀ t,
      obs.2.2 = some t → (output p (Transcript.path obs.1)).Witness t)
    (witness : ∀ stmt, input.Witness stmt → W stmt)
    (witness₂ : ∀ p t, (mid p).Witness t → W₂ p t)
    (hreorder : ∀ stmt w, input.rel stmt w →
      experiment init impl challenges ((R₁.append R₂).runOutcome stmt (witness stmt w)) =ᵈ
        experiment init impl challenges (R₁.appendBoundaryRun R₂ stmt (witness stmt w)))
    (hglue : ∀ tr t w, (mid (Transcript.path tr)).rel t (readWitness₁ ⟨tr, ⟨t, w⟩, some t⟩ t rfl) →
      witness₂ _ t (readWitness₁ ⟨tr, ⟨t, w⟩, some t⟩ t rfl) = w)
    (h₁ : R₁.completeness init impl ⟨prefixDraw plainSig s₁ s₂ challenges⟩ input mid
      (fun _ o => o.1) readWitness₁ witness 0)
    (h₂ : ∀ p state, (R₂ p).completeness (pure state) impl
      ⟨suffixDraw plainSig s₁ s₂ challenges p⟩ (mid p) (output p) (readStatement p)
      (readWitness p) (witness₂ p) 0) :
    (R₁.append R₂).completeness init impl challenges input (splitRelation output)
      (splitReadStatement readStatement) (splitReadWitness output readWitness) witness 0 := by
  simpa only [add_zero] using Reduction.append_completeness R₁ R₂ init impl challenges input mid
    output readWitness₁ readStatement readWitness witness witness₂ hreorder hglue h₁ h₂

end completeness

/-! ## Oracle reductions -/

section oracleQueries

variable {ι σ : Type} {ambient : OracleSpec ι}

/-- Answer the queries of a standalone prefix oracle run from the run interface of the appended
oracle protocol. This is `prefixQueries` for oracle protocols. -/
def oraclePrefixQueries (s₁ : OracleProtocol) (s₂ : Path s₁ → OracleProtocol) :
    QueryImpl (ambient + challengeSpec oracleSig s₁)
      (OracleComp (ambient + challengeSpec oracleSig (s₁.append s₂))) :=
  (((QueryImpl.id' (ambient + challengeSpec oracleSig (s₁.append s₂))).restrictLeft) :
    QueryImpl ambient (OracleComp (ambient + challengeSpec oracleSig (s₁.append s₂)))) +
  QueryImpl.mk (prefixDraw (m := OracleComp (ambient + challengeSpec oracleSig (s₁.append s₂)))
    oracleSig s₁ s₂
    ((QueryImpl.id' (ambient + challengeSpec oracleSig (s₁.append s₂))).restrictRight))

/-- Answer the queries of a standalone suffix oracle run from the run interface of the appended
oracle protocol. This is `suffixQueries` for oracle protocols. -/
def oracleSuffixQueries (s₁ : OracleProtocol) (s₂ : Path s₁ → OracleProtocol) (p : Path s₁) :
    QueryImpl (ambient + challengeSpec oracleSig (s₂ p))
      (OracleComp (ambient + challengeSpec oracleSig (s₁.append s₂))) :=
  (((QueryImpl.id' (ambient + challengeSpec oracleSig (s₁.append s₂))).restrictLeft) :
    QueryImpl ambient (OracleComp (ambient + challengeSpec oracleSig (s₁.append s₂)))) +
  QueryImpl.mk (suffixDraw (m := OracleComp (ambient + challengeSpec oracleSig (s₁.append s₂)))
    oracleSig s₁ s₂
    ((QueryImpl.id' (ambient + challengeSpec oracleSig (s₁.append s₂))).restrictRight) p)

/-- The prefix queries of the appended oracle interface mean the restricted challenge draws. -/
theorem simulateQ_oraclePrefixQueries {s₁ : OracleProtocol} {s₂ : Path s₁ → OracleProtocol}
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (ch : QueryImpl (challengeSpec oracleSig (s₁.append s₂)) ProbComp)
    (t : (ambient + challengeSpec oracleSig s₁).Domain) :
    simulateQ (QueryImpl.addLift impl ch : QueryImpl _ (StateT σ ProbComp))
      (oraclePrefixQueries s₁ s₂ t) =
      (QueryImpl.addLift impl ⟨prefixDraw oracleSig s₁ s₂ ch⟩ :
        QueryImpl _ (StateT σ ProbComp)) t := by
  rcases t with q | c
  · simp only [oraclePrefixQueries, QueryImpl.add_apply_inl, QueryImpl.restrictLeft,
      QueryImpl.id'_apply, simulateQ_spec_query]
    rfl
  · simp only [oraclePrefixQueries, QueryImpl.add_apply_inr]
    rw [← prefixDraw_comp oracleSig (m' := StateT σ ProbComp)
      (fun x => simulateQ (QueryImpl.addLift impl ch : QueryImpl _ (StateT σ ProbComp)) x)]
    simp only [QueryImpl.restrictRight, QueryImpl.id'_apply, simulateQ_spec_query,
      QueryImpl.addLift_def, QueryImpl.add_apply_inr,
      QueryImpl.liftTarget_apply]
    exact prefixDraw_comp oracleSig (fun x => liftM x) s₁ s₂ ch c

/-- The suffix queries of the appended oracle interface mean the restricted challenge draws. -/
theorem simulateQ_oracleSuffixQueries {s₁ : OracleProtocol} {s₂ : Path s₁ → OracleProtocol}
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (ch : QueryImpl (challengeSpec oracleSig (s₁.append s₂)) ProbComp) (p : Path s₁)
    (t : (ambient + challengeSpec oracleSig (s₂ p)).Domain) :
    simulateQ (QueryImpl.addLift impl ch : QueryImpl _ (StateT σ ProbComp))
      (oracleSuffixQueries s₁ s₂ p t) =
      (QueryImpl.addLift impl ⟨suffixDraw oracleSig s₁ s₂ ch p⟩ :
        QueryImpl _ (StateT σ ProbComp)) t := by
  rcases t with q | c
  · simp only [oracleSuffixQueries, QueryImpl.add_apply_inl, QueryImpl.restrictLeft,
      QueryImpl.id'_apply, simulateQ_spec_query]
    rfl
  · simp only [oracleSuffixQueries, QueryImpl.add_apply_inr]
    rw [← suffixDraw_comp oracleSig (m' := StateT σ ProbComp)
      (fun x => simulateQ (QueryImpl.addLift impl ch : QueryImpl _ (StateT σ ProbComp)) x)]
    simp only [QueryImpl.restrictRight, QueryImpl.id'_apply, simulateQ_spec_query,
      QueryImpl.addLift_def, QueryImpl.add_apply_inr,
      QueryImpl.liftTarget_apply]
    exact suffixDraw_comp oracleSig (fun x => liftM x) s₁ s₂ ch p c

/-- Sending ambient queries to the left summand is `liftComp`. -/
theorem simulateQ_inl_eq_liftComp {κ : Type} {chal : OracleSpec κ} {α : Type}
    (x : OracleComp ambient α) :
    simulateQ (⟨fun q => liftM ((ambient + chal).query (.inl q))⟩ :
      QueryImpl ambient (OracleComp (ambient + chal))) x = liftComp x (ambient + chal) := rfl

end oracleQueries

section oracleBoundary

variable {ι σ : Type} {ambient : OracleSpec ι} {inputs : OracleBundle}
  {s₁ : OracleProtocol} {s₂ : Path s₁ → OracleProtocol}
  {S : Type} {W : S × inputs.Data → Type} {T : Path s₁ → Type}
  {middle : Path s₁ → OracleBundle}
  {W₂ : (p : Path s₁) → T p × (middle p).Data → Type}
  {U : (p : Path s₁) → Path (s₂ p) → Type}
  {outputs : (p : Path s₁) → Path (s₂ p) → OracleBundle}
  {Out : (p : Path s₁) → Transcript oracleSig (s₂ p) → Type}

/-- The run of an appended oracle reduction with the prefix decision taken at the boundary: the
standalone run of `R₁`, then the standalone run of `(R₂ p).verifier.runOnAccept` on the prefix
verdict against the handed-over suffix prover. The output claim of an accepted run is the suffix
output claim, transported to the split path. Queries go to the run interface of the appended
protocol. -/
def OracleReduction.appendBoundaryRun
    (R₁ : OracleReduction ambient s₁ S inputs W T middle
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c))
    (R₂ : (p : Path s₁) →
      OracleReduction ambient (s₂ p) (T p) (middle p) (W₂ p) (U p) (outputs p) (Out p))
    (stmt : S) (data : inputs.Data) (w : W (stmt, data)) :
    OracleComp (ambient + challengeSpec oracleSig (s₁.append s₂))
      (Outcome oracleSig (s₁.append s₂) (splitOut Out)
        (splitFamily fun p q => OracleVerifier.Output (U p) (outputs p) q)) := do
  let o ← simulateQ (oraclePrefixQueries s₁ s₂) (R₁.runOutcome stmt data w)
  let r ← simulateQ (oracleSuffixQueries s₁ s₂ (Transcript.path o.1))
    ((R₂ (Transcript.path o.1)).verifier.runOnAccept o.2.2
      ((R₂ (Transcript.path o.1)).prover o.2.1.1.1 o.2.1.1.2 o.2.1.2))
  pure ⟨Transcript.append s₁ s₂ o.1 r.1, splitOut.ofAppend Out o.1 r.1 r.2.1,
    r.2.2.map (sigmaCast (fun p q => OracleVerifier.Output (U p) (outputs p) q)
      (Transcript.paths_eq_split_append o.1 r.1))⟩

/-- The oracle boundary run is the prefix interaction, the prefix decision, the suffix
interaction against the handed-over suffix prover, and the suffix decision on the accepted
claim. -/
theorem OracleReduction.appendBoundaryRun_eq
    (R₁ : OracleReduction ambient s₁ S inputs W T middle
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c))
    (R₂ : (p : Path s₁) →
      OracleReduction ambient (s₂ p) (T p) (middle p) (W₂ p) (U p) (outputs p) (Out p))
    (stmt : S) (data : inputs.Data) (w : W (stmt, data)) :
    let full := ambient + challengeSpec oracleSig (s₁.append s₂)
    let toFull : QueryImpl ambient (OracleComp full) := ⟨fun q => liftM (full.query (.inl q))⟩
    let draw : (c : ChallengeNode oracleSig (s₁.append s₂)) →
        OracleComp full (challengeSpec oracleSig (s₁.append s₂) c) :=
      fun c => liftM (full.query (.inr c))
    R₁.appendBoundaryRun R₂ stmt data w = (do
      let o ← Interaction.TwoParty.Lens.run s₁ (Prover.simulate toFull (R₁.prover stmt data w))
        (sampler oracleSig s₁ (prefixDraw oracleSig s₁ s₂ draw))
      let mid ← simulateQ toFull (R₁.verifier.decideOn stmt data o.1)
      let r ← Interaction.TwoParty.Lens.run _
        (Prover.simulate toFull
          ((R₂ (Transcript.path o.1)).prover o.2.1.1.1 o.2.1.1.2 o.2.1.2))
        (sampler oracleSig _ (suffixDraw oracleSig s₁ s₂ draw (Transcript.path o.1)))
      let v ← simulateQ toFull ((R₂ (Transcript.path o.1)).verifier.decideOnAccept
        (mid.map fun t => (t, R₁.verifier.outputOn stmt data o.1)) r.1)
      pure ⟨Transcript.append s₁ s₂ o.1 r.1, splitOut.ofAppend Out o.1 r.1 r.2.1,
        v.map (sigmaCast (fun p q => OracleVerifier.Output (U p) (outputs p) q)
          (Transcript.paths_eq_split_append o.1 r.1))⟩) := by
  intro full toFull draw
  simp only [OracleReduction.appendBoundaryRun, OracleReduction.runOutcome,
    OracleVerifier.run_eq_decideWith, OracleVerifier.runOnAccept, simulateQ_inl_eq_liftComp,
    simulateQ_bind, simulateQ_pure, bind_assoc]
  unfold oraclePrefixQueries oracleSuffixQueries QueryImpl.restrictLeft QueryImpl.restrictRight
  simp only [QueryImpl.id'_apply]
  rw [simulateQ_run_simulate_sampler]
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
    QueryImpl.simulateQ_add_liftComp_left]
  refine bind_congr fun o => ?_
  refine bind_congr fun mid => ?_
  rw [LawfulMonad.pure_bind]
  rw [simulateQ_run_simulate_sampler]
  simp only [simulateQ_spec_query, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr]
  refine bind_congr fun r => ?_
  refine bind_congr fun v => ?_
  rw [LawfulMonad.pure_bind]

/-- An appended oracle run whose prefix decision makes no ambient query may take that decision
at the boundary: the two runs are equal. -/
theorem OracleReduction.appendBoundaryRun_eq_of_pure
    (R₁ : OracleReduction ambient s₁ S inputs W T middle
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c))
    (R₂ : (p : Path s₁) →
      OracleReduction ambient (s₂ p) (T p) (middle p) (W₂ p) (U p) (outputs p) (Out p))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun p => (R₂ p).verifier)
    (stmt : S) (data : inputs.Data) (w : W (stmt, data))
    (hpure : ∀ p v d, ∃ r, R₁.verifier.decideWith stmt p v d = pure r) :
    (R₁.append R₂ compatible).runOutcome stmt data w = R₁.appendBoundaryRun R₂ stmt data w := by
  rw [OracleReduction.append_runOutcome_eq_onAccept, OracleReduction.appendBoundaryRun_eq]
  refine bind_congr fun o => ?_
  obtain ⟨r, hr⟩ := hpure (Transcript.path o.1) (toView s₁ o.1) (data, oracleMessages s₁ o.1)
  have hr' : R₁.verifier.decideOn stmt data o.1 = pure r := hr
  rw [hr', simulateQ_pure]
  rw [LawfulMonad.pure_bind]
  refine bind_congr fun x => ?_
  rw [LawfulMonad.pure_bind]

/-- With a stateless ambient implementation an appended oracle run may take the prefix decision
at the boundary: the two experiments are equal in distribution. -/
theorem OracleReduction.appendBoundaryRun_evalDistEq_of_stateless
    (R₁ : OracleReduction ambient s₁ S inputs W T middle
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c))
    (R₂ : (p : Path s₁) →
      OracleReduction ambient (s₂ p) (T p) (middle p) (W₂ p) (U p) (outputs p) (Out p))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun p => (R₂ p).verifier)
    (stmt : S) (data : inputs.Data) (w : W (stmt, data))
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec oracleSig (s₁.append s₂)) ProbComp) :
    experiment init (g.liftTarget (StateT σ ProbComp)) challenges
        ((R₁.append R₂ compatible).runOutcome stmt data w) =ᵈ
      experiment init (g.liftTarget (StateT σ ProbComp)) challenges
        (R₁.appendBoundaryRun R₂ stmt data w) := by
  rw [OracleReduction.append_runOutcome_eq_onAccept, OracleReduction.appendBoundaryRun_eq,
    experiment_bind, experiment_bind]
  refine EvalDistEq.bind (EvalDistEq.refl _) fun b => ?_
  simp only [experimentResume, simulateQ_inl_eq_liftComp, simulateQ_bind, QueryImpl.addLift_def,
    QueryImpl.simulateQ_add_liftComp_left, QueryImpl.liftTarget_self, simulateQ_liftTarget]
  have hswap : ∀ {α β γ : Type} (Y : StateT σ ProbComp β) (A : ProbComp α)
      (Z : β → α → StateT σ ProbComp γ) (state : σ),
      (Y >>= fun r => (liftM A : StateT σ ProbComp α) >>= fun a => Z r a).run' state =ᵈ
        ((liftM A : StateT σ ProbComp α) >>= fun a => Y >>= fun r => Z r a).run' state := by
    intro α β γ Y A Z state
    simp only [StateT.run'_eq, StateT.run_bind, liftM, monadLift, MonadLift.monadLift,
      StateT.run_lift, bind_assoc]
    exact (EvalDistEq.bind_bind_swap (Y.run state) A
      (fun p a => (Z p.1 a).run p.2)).map Prod.fst
  exact hswap _ _ _ _

end oracleBoundary

section oracleCompleteness

variable {ι σ : Type} {ambient : OracleSpec ι} {inputs : OracleBundle}
  {s₁ : OracleProtocol} {s₂ : Path s₁ → OracleProtocol}
  {S : Type} {W : S × inputs.Data → Type} {T : Path s₁ → Type}
  {middle : Path s₁ → OracleBundle}
  {W₂ : (p : Path s₁) → T p × (middle p).Data → Type}
  {U : (p : Path s₁) → Path (s₂ p) → Type}
  {outputs : (p : Path s₁) → Path (s₂ p) → OracleBundle}
  {Out : (p : Path s₁) → Transcript oracleSig (s₂ p) → Type}

/-- Completeness of an appended oracle reduction, with error `ε₁ + ε₂`. This is
`Reduction.append_completeness` for oracle reductions. Claims carry their oracle data: the prefix
prover hands over a claim `c`, an intermediate statement with its oracle data, and a witness
`w : W₂ p c`. The relation `mid` judges claims, and `output p` judges the suffix output claims.

* `hglue`: on an honest prefix outcome, which hands over `⟨c, w⟩` and is accepted with `c`, the
  intermediate witness read from it converts back to `w` under `witness₂`.
* `hreorder`: taking the prefix decision at the boundary
  (`OracleReduction.appendBoundaryRun`) leaves the law of the experiment unchanged.
  `OracleReduction.append_completeness_of_pure` and
  `OracleReduction.append_completeness_of_stateless` discharge it.

The certificate `compatible` does not appear in the hypotheses. On an accepted run the composed
output data is the suffix output data (`OracleReduction.append_runOutcome_eq_onAccept`). -/
theorem OracleReduction.append_completeness
    (R₁ : OracleReduction ambient s₁ S inputs W T middle
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c))
    (R₂ : (p : Path s₁) →
      OracleReduction ambient (s₂ p) (T p) (middle p) (W₂ p) (U p) (outputs p) (Out p))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun p => (R₂ p).verifier)
    (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig (s₁.append s₂)) ProbComp)
    (input : PromiseRelation (S × inputs.Data))
    (mid : PromiseRelation.Family (Path s₁) (OracleVerifier.Output T middle))
    (output : (p : Path s₁) →
      PromiseRelation.Family (Path (s₂ p)) (OracleVerifier.Output (U p) (outputs p)))
    (readWitness₁ : ∀ obs : Outcome oracleSig s₁
        (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c)
        (OracleVerifier.Output T middle),
      ∀ c, obs.2.2 = some c → (mid (Transcript.path obs.1)).Witness c)
    (readStatement : ∀ p tr, Out p tr → OracleVerifier.Output (U p) (outputs p) tr.path)
    (readWitness : ∀ p, ∀ obs : Outcome oracleSig (s₂ p) (Out p)
        (OracleVerifier.Output (U p) (outputs p)), ∀ t,
      obs.2.2 = some t → (output p (Transcript.path obs.1)).Witness t)
    (witness : ∀ stmt, input.Witness stmt → W stmt)
    (witness₂ : ∀ p c, (mid p).Witness c → W₂ p c) {ε₁ ε₂ : ℝ≥0∞}
    (hreorder : ∀ stmt w, input.rel stmt w →
      experiment init impl challenges
          ((R₁.append R₂ compatible).runOutcome stmt.1 stmt.2 (witness stmt w)) =ᵈ
        experiment init impl challenges
          (R₁.appendBoundaryRun R₂ stmt.1 stmt.2 (witness stmt w)))
    (hglue : ∀ tr c w, (mid (Transcript.path tr)).rel c
        (readWitness₁ ⟨tr, ⟨c, w⟩, some c⟩ c rfl) →
      witness₂ _ c (readWitness₁ ⟨tr, ⟨c, w⟩, some c⟩ c rfl) = w)
    (h₁ : R₁.completeness init impl ⟨prefixDraw oracleSig s₁ s₂ challenges⟩ input mid
      (fun _ o => o.1) readWitness₁ witness ε₁)
    (h₂ : ∀ p state, (R₂ p).completeness (pure state) impl
      ⟨suffixDraw oracleSig s₁ s₂ challenges p⟩ (mid p) (output p) (readStatement p)
      (readWitness p) (witness₂ p) ε₂) :
    (R₁.append R₂ compatible).completeness init impl challenges input (splitRelation output)
      (splitReadStatement readStatement) (splitReadWitness output readWitness) witness
      (ε₁ + ε₂) := by
  let : MeasurableSpace (Outcome oracleSig (s₁.append s₂) (splitOut Out)
    (splitFamily fun p q => OracleVerifier.Output (U p) (outputs p) q)) := ⊤
  refine ⟨MeasurableSpace.measurableSet_top, fun stmt w hrel => ?_⟩
  have hfst : ∀ {α κ : Type} {chal : OracleSpec κ} (ch : QueryImpl chal ProbComp)
      (x : OracleComp (ambient + chal) α),
      experiment init impl ch x = Prod.fst <$> experimentWithState init impl ch x := by
    intro α κ chal ch x
    simp only [experiment, experimentWithState, StateT.run'_eq, _root_.map_bind]
  change 1 - (ε₁ + ε₂) ≤ 𝒟[experiment init impl challenges
    ((R₁.append R₂ compatible).runOutcome stmt.1 stmt.2 (witness stmt w))] _
  rw [← prEvent_eq_evalDist_of_discrete, (hreorder stmt w hrel).prEvent_eq,
    OracleReduction.appendBoundaryRun, experiment_bind,
    experimentWithState_simulateQ init impl challenges _ _
      (simulateQ_oraclePrefixQueries impl challenges)]
  refine (ENNReal.one_sub_add_le_mul ε₁ ε₂).trans
    (mul_le_prEvent_bind_of_forall _ _ (fun b => (OutputJudgement.ofOutcome mid
      (fun _ o => o.1) readWitness₁).honest b.1) _ ?_ ?_)
  · let : MeasurableSpace (Outcome oracleSig s₁
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c)
      (OracleVerifier.Output T middle)) := ⊤
    have h := h₁.2 stmt w hrel
    change 1 - ε₁ ≤ 𝒟[experiment init impl ⟨prefixDraw oracleSig s₁ s₂ challenges⟩
      (R₁.runOutcome stmt.1 stmt.2 (witness stmt w))] _ at h
    rw [← prEvent_eq_evalDist_of_discrete, hfst, prEvent_map] at h
    exact h
  · rintro ⟨⟨tr₁, ⟨c, w'⟩, verdict⟩, state⟩ hb
    change ∃ c' : OracleVerifier.Output T middle (Transcript.path tr₁), ∃ hv : verdict = some c',
      c = c' ∧ (mid (Transcript.path tr₁)).rel c' (readWitness₁ ⟨tr₁, ⟨c, w'⟩, verdict⟩ c' hv)
      at hb
    obtain ⟨c', rfl, rfl, hr⟩ := hb
    have hw := hglue tr₁ c w' hr
    have hres : ∀ {α β : Type} (f : α → β) (x : OracleComp _ α),
        experimentResume impl challenges state (x >>= fun a => pure (f a)) =
          f <$> experimentResume impl challenges state x := by
      intro α β f x
      rw [show (x >>= fun a => pure (f a)) = f <$> x from (map_eq_bind_pure_comp _ f x).symm]
      simp only [experimentResume, simulateQ_map, StateT.run'_eq, StateT.run_map,
        Functor.map_map]
    dsimp only
    rw [hres, prEvent_map, experimentResume_simulateQ impl challenges _ _
      (simulateQ_oracleSuffixQueries impl challenges _), OracleVerifier.runOnAccept_some]
    have h := (h₂ (Transcript.path tr₁) state).2 c _ hr
    let : MeasurableSpace (Outcome oracleSig (s₂ (Transcript.path tr₁)) (Out _)
      (OracleVerifier.Output (U _) (outputs _))) := ⊤
    change 1 - ε₂ ≤ 𝒟[experiment (pure state) impl
      ⟨suffixDraw oracleSig s₁ s₂ challenges (Transcript.path tr₁)⟩
      ((R₂ (Transcript.path tr₁)).runOutcome c.1 c.2 (witness₂ _ c _))] _ at h
    rw [← prEvent_eq_evalDist_of_discrete, hw] at h
    refine h.trans (le_of_eq (prEvent_congr _ _ _ fun r => ?_))
    rcases r with ⟨tr₂, out, v⟩
    exact (splitJudgement_honest_append (U := fun p q => OracleVerifier.Output (U p) (outputs p) q)
      output readStatement readWitness tr₁ tr₂ out v).symm

/-- Completeness of an appended oracle reduction whose prefix decision makes no ambient query. -/
theorem OracleReduction.append_completeness_of_pure
    (R₁ : OracleReduction ambient s₁ S inputs W T middle
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c))
    (R₂ : (p : Path s₁) →
      OracleReduction ambient (s₂ p) (T p) (middle p) (W₂ p) (U p) (outputs p) (Out p))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun p => (R₂ p).verifier)
    (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig (s₁.append s₂)) ProbComp)
    (input : PromiseRelation (S × inputs.Data))
    (mid : PromiseRelation.Family (Path s₁) (OracleVerifier.Output T middle))
    (output : (p : Path s₁) →
      PromiseRelation.Family (Path (s₂ p)) (OracleVerifier.Output (U p) (outputs p)))
    (readWitness₁ : ∀ obs : Outcome oracleSig s₁
        (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c)
        (OracleVerifier.Output T middle),
      ∀ c, obs.2.2 = some c → (mid (Transcript.path obs.1)).Witness c)
    (readStatement : ∀ p tr, Out p tr → OracleVerifier.Output (U p) (outputs p) tr.path)
    (readWitness : ∀ p, ∀ obs : Outcome oracleSig (s₂ p) (Out p)
        (OracleVerifier.Output (U p) (outputs p)), ∀ t,
      obs.2.2 = some t → (output p (Transcript.path obs.1)).Witness t)
    (witness : ∀ stmt, input.Witness stmt → W stmt)
    (witness₂ : ∀ p c, (mid p).Witness c → W₂ p c) {ε₁ ε₂ : ℝ≥0∞}
    (hpure : ∀ stmt p v d, ∃ r, R₁.verifier.decideWith stmt p v d = pure r)
    (hglue : ∀ tr c w, (mid (Transcript.path tr)).rel c
        (readWitness₁ ⟨tr, ⟨c, w⟩, some c⟩ c rfl) →
      witness₂ _ c (readWitness₁ ⟨tr, ⟨c, w⟩, some c⟩ c rfl) = w)
    (h₁ : R₁.completeness init impl ⟨prefixDraw oracleSig s₁ s₂ challenges⟩ input mid
      (fun _ o => o.1) readWitness₁ witness ε₁)
    (h₂ : ∀ p state, (R₂ p).completeness (pure state) impl
      ⟨suffixDraw oracleSig s₁ s₂ challenges p⟩ (mid p) (output p) (readStatement p)
      (readWitness p) (witness₂ p) ε₂) :
    (R₁.append R₂ compatible).completeness init impl challenges input (splitRelation output)
      (splitReadStatement readStatement) (splitReadWitness output readWitness) witness
      (ε₁ + ε₂) :=
  OracleReduction.append_completeness R₁ R₂ compatible init impl challenges input mid output
    readWitness₁ readStatement readWitness witness witness₂
    (fun stmt _ _ => OracleReduction.appendBoundaryRun_eq_of_pure R₁ R₂ compatible stmt.1
      stmt.2 _ (hpure stmt.1) ▸ .refl _)
    hglue h₁ h₂

/-- Completeness of an appended oracle reduction under a stateless ambient implementation. -/
theorem OracleReduction.append_completeness_of_stateless
    (R₁ : OracleReduction ambient s₁ S inputs W T middle
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c))
    (R₂ : (p : Path s₁) →
      OracleReduction ambient (s₂ p) (T p) (middle p) (W₂ p) (U p) (outputs p) (Out p))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun p => (R₂ p).verifier)
    (init : ProbComp σ) (g : QueryImpl ambient ProbComp)
    (challenges : QueryImpl (challengeSpec oracleSig (s₁.append s₂)) ProbComp)
    (input : PromiseRelation (S × inputs.Data))
    (mid : PromiseRelation.Family (Path s₁) (OracleVerifier.Output T middle))
    (output : (p : Path s₁) →
      PromiseRelation.Family (Path (s₂ p)) (OracleVerifier.Output (U p) (outputs p)))
    (readWitness₁ : ∀ obs : Outcome oracleSig s₁
        (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c)
        (OracleVerifier.Output T middle),
      ∀ c, obs.2.2 = some c → (mid (Transcript.path obs.1)).Witness c)
    (readStatement : ∀ p tr, Out p tr → OracleVerifier.Output (U p) (outputs p) tr.path)
    (readWitness : ∀ p, ∀ obs : Outcome oracleSig (s₂ p) (Out p)
        (OracleVerifier.Output (U p) (outputs p)), ∀ t,
      obs.2.2 = some t → (output p (Transcript.path obs.1)).Witness t)
    (witness : ∀ stmt, input.Witness stmt → W stmt)
    (witness₂ : ∀ p c, (mid p).Witness c → W₂ p c) {ε₁ ε₂ : ℝ≥0∞}
    (hglue : ∀ tr c w, (mid (Transcript.path tr)).rel c
        (readWitness₁ ⟨tr, ⟨c, w⟩, some c⟩ c rfl) →
      witness₂ _ c (readWitness₁ ⟨tr, ⟨c, w⟩, some c⟩ c rfl) = w)
    (h₁ : R₁.completeness init (g.liftTarget (StateT σ ProbComp))
      ⟨prefixDraw oracleSig s₁ s₂ challenges⟩ input mid (fun _ o => o.1) readWitness₁ witness ε₁)
    (h₂ : ∀ p state, (R₂ p).completeness (pure state) (g.liftTarget (StateT σ ProbComp))
      ⟨suffixDraw oracleSig s₁ s₂ challenges p⟩ (mid p) (output p) (readStatement p)
      (readWitness p) (witness₂ p) ε₂) :
    (R₁.append R₂ compatible).completeness init (g.liftTarget (StateT σ ProbComp)) challenges
      input (splitRelation output) (splitReadStatement readStatement)
      (splitReadWitness output readWitness) witness (ε₁ + ε₂) :=
  OracleReduction.append_completeness R₁ R₂ compatible init _ challenges input mid output
    readWitness₁ readStatement readWitness witness witness₂
    (fun stmt _ _ => OracleReduction.appendBoundaryRun_evalDistEq_of_stateless R₁ R₂ compatible
      stmt.1 stmt.2 _ init g challenges)
    hglue h₁ h₂

/-- Perfect completeness of an appended oracle reduction, under the same glue and
decision-order hypotheses as `OracleReduction.append_completeness`. -/
theorem OracleReduction.append_perfectCompleteness
    (R₁ : OracleReduction ambient s₁ S inputs W T middle
      (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c))
    (R₂ : (p : Path s₁) →
      OracleReduction ambient (s₂ p) (T p) (middle p) (W₂ p) (U p) (outputs p) (Out p))
    (compatible : OracleVerifier.OutputCompatibility R₁.verifier fun p => (R₂ p).verifier)
    (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig (s₁.append s₂)) ProbComp)
    (input : PromiseRelation (S × inputs.Data))
    (mid : PromiseRelation.Family (Path s₁) (OracleVerifier.Output T middle))
    (output : (p : Path s₁) →
      PromiseRelation.Family (Path (s₂ p)) (OracleVerifier.Output (U p) (outputs p)))
    (readWitness₁ : ∀ obs : Outcome oracleSig s₁
        (fun tr => (c : OracleVerifier.Output T middle tr.path) × W₂ tr.path c)
        (OracleVerifier.Output T middle),
      ∀ c, obs.2.2 = some c → (mid (Transcript.path obs.1)).Witness c)
    (readStatement : ∀ p tr, Out p tr → OracleVerifier.Output (U p) (outputs p) tr.path)
    (readWitness : ∀ p, ∀ obs : Outcome oracleSig (s₂ p) (Out p)
        (OracleVerifier.Output (U p) (outputs p)), ∀ t,
      obs.2.2 = some t → (output p (Transcript.path obs.1)).Witness t)
    (witness : ∀ stmt, input.Witness stmt → W stmt)
    (witness₂ : ∀ p c, (mid p).Witness c → W₂ p c)
    (hreorder : ∀ stmt w, input.rel stmt w →
      experiment init impl challenges
          ((R₁.append R₂ compatible).runOutcome stmt.1 stmt.2 (witness stmt w)) =ᵈ
        experiment init impl challenges
          (R₁.appendBoundaryRun R₂ stmt.1 stmt.2 (witness stmt w)))
    (hglue : ∀ tr c w, (mid (Transcript.path tr)).rel c
        (readWitness₁ ⟨tr, ⟨c, w⟩, some c⟩ c rfl) →
      witness₂ _ c (readWitness₁ ⟨tr, ⟨c, w⟩, some c⟩ c rfl) = w)
    (h₁ : R₁.completeness init impl ⟨prefixDraw oracleSig s₁ s₂ challenges⟩ input mid
      (fun _ o => o.1) readWitness₁ witness 0)
    (h₂ : ∀ p state, (R₂ p).completeness (pure state) impl
      ⟨suffixDraw oracleSig s₁ s₂ challenges p⟩ (mid p) (output p) (readStatement p)
      (readWitness p) (witness₂ p) 0) :
    (R₁.append R₂ compatible).completeness init impl challenges input (splitRelation output)
      (splitReadStatement readStatement) (splitReadWitness output readWitness) witness
      0 := by
  simpa only [add_zero] using OracleReduction.append_completeness R₁ R₂ compatible init impl
    challenges input mid output readWitness₁ readStatement readWitness witness witness₂ hreorder
    hglue h₁ h₂

end oracleCompleteness

end Interactive
