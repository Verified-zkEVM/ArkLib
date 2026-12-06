/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Soundness
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeSoundness
public import ArkLib.Interactive.Security.Completeness

/-!
# Lifting reductions into a larger context

A context lens relates an outer reduction's inputs and outputs to an inner reduction's. Its
statement part projects the outer input statement to the inner one and lifts an inner output
statement back. Its witness part does the same for the prover's input witness and output.

* `Verifier.liftContext` decides with the inner verifier on the projected statement and lifts
  an accepted output. The decision stays passive.
* `Generic.Prover.liftContext` runs the inner prover on the projected input and maps its output. It
  changes no node slot.
* `Verifier.liftContext_run` and `Reduction.liftContext_runOutcome` state that a lifted run is a
  post-map of the inner run on the projected input. The verifier lemma holds for every prover.

Lens conditions are `Prop`-valued structures passed explicitly. Each is guarded by a
compatibility predicate on inner output statements, `Verifier.Compatible` for plain
verifiers, so the oracle layer reuses them with its own predicate.

* `StatementLens.IsSound` transfers soundness and round-by-round soundness.
* `ContextLens.IsComplete` transfers completeness at the same error.
* `ExtractorLens.IsKnowledgeSound` transfers round-by-round knowledge soundness.

The round-by-round transfers are first proved for the generic predicates
(`rbrSoundness_liftContext` and `rbrKnowledgeSoundness_liftContext`) from an implication
between the leaf acceptance predicates. See `docs/design/interaction-layer/lift-context.md`.
-/

@[expose] public section

universe u uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle
open scoped ENNReal

/-! ### Lenses -/

/-- Project an outer input statement to an inner one, and lift an inner output statement at a
shape path back to an outer one. Output statement types are indexed by the shape path. -/
structure StatementLens {P : PFunctor.{uA, 0}} (protocol : FreeM P Unit)
    (OuterIn : Type) (InnerIn : Type) (OuterOut : Path protocol → Type)
    (InnerOut : Path protocol → Type) where
  /-- The inner input statement. -/
  proj : OuterIn → InnerIn
  /-- The outer output statement from the outer input and an inner output at a path. -/
  lift : OuterIn → (path : Path protocol) → InnerOut path → OuterOut path

/-- Project an outer input witness to an inner one, and lift the inner prover's output on a
completed transcript back to an outer one. -/
structure WitnessLens {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    (protocol : FreeM P Unit) {OuterIn InnerIn : Type} (projStmt : OuterIn → InnerIn)
    (OuterWit : OuterIn → Type) (InnerWit : InnerIn → Type)
    (OuterOut : Generic.Transcript roles protocol → Type) (InnerOut : Generic.Transcript roles
      protocol →
      Type) where
  /-- The inner input witness, for the projected inner statement. -/
  proj : (stmt : OuterIn) → OuterWit stmt → InnerWit (projStmt stmt)
  /-- The outer prover output from the outer input and the inner prover output. -/
  lift : (stmt : OuterIn) → OuterWit stmt → (tr : Generic.Transcript roles protocol) → InnerOut tr →
    OuterOut tr

/-- A statement lens and a witness lens over the same outer input statement. -/
structure ContextLens {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    (protocol : FreeM P Unit) (OuterIn : Type) (InnerIn : Type)
    (OuterWit : OuterIn → Type) (InnerWit : InnerIn → Type)
    (OuterStmtOut InnerStmtOut : Path protocol → Type)
    (OuterOut InnerOut : Generic.Transcript roles protocol → Type) where
  /-- The statement part. -/
  stmt : StatementLens protocol OuterIn InnerIn OuterStmtOut InnerStmtOut
  /-- The witness part. -/
  wit : WitnessLens roles protocol stmt.proj OuterWit InnerWit OuterOut InnerOut

/-- A statement lens with the maps that knowledge extraction runs backwards: an outer output
witness projects to an inner one, and an inner input witness lifts to an outer one using the
completed transcript and the outer output witness. -/
structure ExtractorLens {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    (protocol : FreeM P Unit) (OuterIn : Type) (InnerIn : Type)
    (OuterStmtOut InnerStmtOut : Path protocol → Type)
    (OuterWitIn : OuterIn → Type) (InnerWitIn : InnerIn → Type)
    (OuterWitOut : OuterIn → Generic.Transcript roles protocol → Type)
    (InnerWitOut : InnerIn → Generic.Transcript roles protocol → Type) where
  /-- The statement part. -/
  stmt : StatementLens protocol OuterIn InnerIn OuterStmtOut InnerStmtOut
  /-- The inner output witness extracted from an outer one. -/
  witOutProj : ∀ x tr, OuterWitOut x tr → InnerWitOut (stmt.proj x) tr
  /-- The outer input witness built from an inner one. -/
  witInLift : ∀ x tr, OuterWitOut x tr → InnerWitIn (stmt.proj x) → OuterWitIn x

/-! ### Lifting -/

/-- Run the inner prover on the projected input and map its output through the witness lens.
Every node slot is the inner prover's slot. -/
def Generic.Prover.liftContext {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {ι : Type} {ambient : OracleSpec.{0, 0} ι} {protocol : FreeM P Unit}
    {OuterIn : Type} {InnerIn : Type} {OuterWit : OuterIn → Type} {InnerWit : InnerIn → Type}
    {OuterOut InnerOut : Generic.Transcript roles protocol → Type}
    (proj : OuterIn → InnerIn) (lens : WitnessLens roles protocol proj OuterWit InnerWit OuterOut
      InnerOut)
    (prover : (stmt : InnerIn) → InnerWit stmt → Generic.Prover roles ambient protocol InnerOut)
    (stmt : OuterIn) (wit : OuterWit stmt) : Generic.Prover roles ambient protocol OuterOut :=
  Strategy.mapOutput (lens.lift stmt wit) (prover (proj stmt) (lens.proj stmt wit))

/-- Decide with the inner verifier on the projected statement and lift an accepted output. -/
def Verifier.liftContext {ι : Type} {ambient : OracleSpec.{0, 0} ι} {protocol : Protocol}
    {OuterIn : Type} {InnerIn : Type} {OuterOut InnerOut : Path protocol → Type}
    (lens : StatementLens protocol OuterIn InnerIn OuterOut InnerOut)
    (V : Verifier ambient protocol InnerIn InnerOut) : Verifier ambient protocol OuterIn
      OuterOut where
  decide stmt path v := lens.lift stmt path <$> V.decide (lens.proj stmt) path v

/-- Lift both parties of a reduction along a context lens. -/
def Reduction.liftContext {ι : Type} {ambient : OracleSpec.{0, 0} ι} {protocol : Protocol}
    {OuterIn : Type} {InnerIn : Type} {OuterWit : OuterIn → Type} {InnerWit : InnerIn → Type}
    {OuterStmtOut InnerStmtOut : Path protocol → Type}
    {OuterOut InnerOut : Generic.Transcript plainRoles protocol → Type}
    (lens : ContextLens plainRoles protocol OuterIn InnerIn OuterWit InnerWit OuterStmtOut
      InnerStmtOut
      OuterOut InnerOut)
    (R : Reduction ambient protocol InnerIn InnerWit InnerStmtOut InnerOut) :
    Reduction ambient protocol OuterIn OuterWit OuterStmtOut OuterOut where
  prover := Generic.Prover.liftContext lens.stmt.proj lens.wit R.prover
  verifier := R.verifier.liftContext lens.stmt

/-! ### Run lemmas -/

/-- Simulating a prover commutes with mapping its output. -/
theorem Generic.Prover.simulate_mapOutput {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {ι : Type} {ambient : OracleSpec.{0, 0} ι} {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl ambient m) :
    (protocol : FreeM P Unit) → {A B : Generic.Transcript roles protocol → Type} →
    (f : ∀ tr, A tr → B tr) → (p : Generic.Prover roles ambient protocol A) →
    Generic.Prover.simulate impl (Strategy.mapOutput f p) = Strategy.mapOutput f
      (Generic.Prover.simulate impl p)
  | .pure _, _, _, f, p => by
    change simulateQ impl (f _ <$> p) = f _ <$> simulateQ impl p
    rw [simulateQ_map]
  | .liftBind a rest, _, _, f, p => by
    rw [Generic.Prover.simulate_node, Generic.Prover.simulate_node]
    change _ <$> simulateQ impl (Choice.map .focal (owner roles a) _ <$> p) =
      Choice.map .focal (owner roles a) _ <$> (_ <$> simulateQ impl p)
    rw [simulateQ_map, Functor.map_map, Functor.map_map]
    refine congrArg (· <$> _) (funext fun v => ?_)
    refine (congrFun (Choice.map_comp _ _ _ _) v).trans ?_
    refine Eq.trans ?_ (congrFun (Choice.map_comp _ _ _ _) v).symm
    exact congrArg (fun g => Choice.map .focal (owner roles a) g v)
      (funext fun x => funext fun r => Generic.Prover.simulate_mapOutput impl _ (fun tr => f ⟨x,
        tr⟩) r)

/-- Running a focal strategy with a mapped output maps the focal output of the run. -/
theorem run_mapOutput_focal {P : PFunctor.{uA, u}} {roles : PFunctor.Lens P rolePoly.{u}}
    {m : Type u → Type u} [Monad m] [LawfulMonad m] (protocol : FreeM P PUnit.{u + 1})
    {A B C : PathAlong roles protocol → Type u} (f : ∀ tr, A tr → B tr) (p : Focal roles m protocol
      A)
    (c : Counterpart roles m protocol C) :
    Interaction.TwoParty.Lens.run protocol (Strategy.mapOutput f p) c =
      (fun r => ⟨r.1, f r.1 r.2.1, r.2.2⟩) <$> Interaction.TwoParty.Lens.run protocol p c := by
  have h := run_mapOutput_mapOutput protocol f (fun _ x => x) p c
  rw [Strategy.mapOutput_id] at h
  rw [h, map_eq_bind_pure_comp]
  refine bind_congr fun r => ?_
  obtain ⟨tr, a, b⟩ := r
  rfl

/-- Running against a prover with a mapped output maps the prover output of the outcome. -/
theorem Verifier.run_mapOutput {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol : Protocol} {StmtIn : Type} {StmtOut : Path protocol → Type} {A B : Generic.Transcript
      plainRoles protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn) (f : ∀ tr, A tr → B tr)
    (p : Generic.Prover plainRoles ambient protocol A) :
    V.run stmt (Strategy.mapOutput f p) =
      (fun obs => ⟨obs.1, f obs.1 obs.2.1, obs.2.2⟩) <$> V.run stmt p := by
  unfold Verifier.run
  rw [Generic.Prover.simulate_mapOutput]
  have h := run_mapOutput_mapOutput protocol f (fun _ x => x)
    (p.simulate (QueryImpl.ofLift ambient (OracleComp (ambient + challengeSpec plainRoles
      protocol))))
    (sampler plainRoles protocol (QueryImpl.ofLift (challengeSpec plainRoles protocol)
      (OracleComp (ambient + challengeSpec plainRoles protocol))))
  rw [Strategy.mapOutput_id] at h
  rw [h]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨tr, a, b⟩ := r
  simp

/-- A lifted verifier's run against any prover is the inner run on the projected statement,
with an accepted output lifted. -/
theorem Verifier.liftContext_run {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol : Protocol} {OuterIn : Type} {InnerIn : Type}
    {OuterOut InnerOut : Path protocol → Type} {ProverOut : Generic.Transcript plainRoles protocol →
      Type}
    (lens : StatementLens protocol OuterIn InnerIn OuterOut InnerOut)
    (V : Verifier ambient protocol InnerIn InnerOut) (stmt : OuterIn) (p : Generic.Prover plainRoles
      ambient protocol
      ProverOut) :
    (V.liftContext lens).run stmt p =
      (fun obs => ⟨obs.1, obs.2.1, obs.2.2.map (lens.lift stmt obs.1.path)⟩) <$>
        V.run (lens.proj stmt) p := by
  simp only [Verifier.run, Verifier.liftContext, map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, ⟨⟩⟩ := r
  simp only [OptionT.run_bind, Option.elimM, liftComp_bind, bind_assoc]
  refine bind_congr fun o => ?_
  cases o <;> simp

/-! ### Compatibility -/

/-- An inner output statement is compatible with an inner input statement at a path when the
decision can return it on some view of that path. -/
def Verifier.Compatible {ι : Type} {ambient : OracleSpec.{0, 0} ι} {protocol : Protocol}
    {StmtIn : Type} {StmtOut : Path protocol → Type} (V : Verifier ambient protocol StmtIn StmtOut)
      (stmt : StmtIn) (path : Path protocol)
    (t : StmtOut path) : Prop :=
  ∃ v : PlainView protocol path, some t ∈ support (V.decide stmt path v).run

/-- Every accepted output of a run is compatible with its input statement. -/
theorem Verifier.compatible_of_mem_support_run {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol : Protocol} {StmtIn : Type} {StmtOut : Path protocol → Type} {ProverOut :
      Generic.Transcript
      plainRoles protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn) (p : Generic.Prover plainRoles
      ambient
      protocol ProverOut)
    {obs : Outcome plainRoles protocol ProverOut StmtOut} (h : obs ∈ support (V.run stmt p))
      {t : StmtOut obs.1.path}
    (ht : obs.2.2 = some t) : V.Compatible stmt obs.1.path t := by
  have hv := V.verdict_mem_support_run stmt p h
  rw [ht] at hv
  exact ⟨toPlainView protocol obs.1, hv⟩

/-- Every accepted output with positive acceptance probability is compatible with its input
statement. -/
theorem Verifier.compatible_of_mem_support_simulateQ {ι σ : Type} {ambient : OracleSpec ι}
    {protocol : Protocol} {StmtIn : Type} {StmtOut : Path protocol → Type} (V : Verifier ambient
      protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (stmt : StmtIn) (tr : Generic.Transcript
      plainRoles
      protocol)
    {state final : σ} {t : StmtOut tr.path}
    (h : (some t, final) ∈ support
      ((simulateQ impl (V.decide stmt tr.path (toPlainView protocol tr)).run).run state)) :
    V.Compatible stmt tr.path t :=
  ⟨toPlainView protocol tr, mem_support_of_mem_support_simulateQ_run impl _ state h⟩

/-! ### Lens conditions -/

section Conditions

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {protocol : FreeM P Unit}
  {OuterIn : Type} {InnerIn : Type} {OuterWit : OuterIn → Type} {InnerWit : InnerIn → Type}
  {OuterStmtOut InnerStmtOut : Path protocol → Type} {OuterOut InnerOut : Generic.Transcript roles
      protocol
    → Type}

/-- A sound statement lens projects an outer statement outside the outer input language to an
inner statement outside the inner input language. On such a statement, a compatible inner output
whose lift is in the outer output language is in the inner output language. -/
structure StatementLens.IsSound
    (lens : StatementLens protocol OuterIn InnerIn OuterStmtOut InnerStmtOut)
    (outerLanguage : Set OuterIn) (innerLanguage : Set InnerIn)
    (outerOutputLanguage : (path : Path protocol) → Set (OuterStmtOut path))
    (innerOutputLanguage : (path : Path protocol) → Set (InnerStmtOut path))
    (compat : InnerIn → (path : Path protocol) → InnerStmtOut path → Prop) : Prop where
  /-- A statement outside the outer language projects outside the inner language. -/
  proj_sound : ∀ stmt ∉ outerLanguage, lens.proj stmt ∉ innerLanguage
  /-- On a statement outside the outer language, a compatible inner output whose lift is in the
  outer output language is in the inner output language. -/
  lift_sound : ∀ stmt path stmtOut, stmt ∉ outerLanguage →
    compat (lens.proj stmt) path stmtOut →
    lens.lift stmt path stmtOut ∈ outerOutputLanguage path →
    stmtOut ∈ innerOutputLanguage path

/-- A context lens preserves completeness: a valid outer input projects to a valid inner input
with the chosen honest witnesses, and a compatible honest inner outcome lifts to an honest outer
outcome. -/
structure ContextLens.IsComplete
    (lens : ContextLens roles protocol OuterIn InnerIn OuterWit InnerWit OuterStmtOut InnerStmtOut
      OuterOut InnerOut)
    (inputO : Relation OuterIn) (inputI : Relation InnerIn)
    (witnessO : ∀ stmt, inputO.Witness stmt → OuterWit stmt)
    (witnessI : ∀ stmt, inputI.Witness stmt → InnerWit stmt)
    (honestO : ((tr : Generic.Transcript roles protocol) × OuterOut tr × Option (OuterStmtOut
      tr.path))
      → Prop)
    (honestI : ((tr : Generic.Transcript roles protocol) × InnerOut tr × Option (InnerStmtOut
      tr.path))
      → Prop)
    (compat : InnerIn → (path : Path protocol) → InnerStmtOut path → Prop) : Prop where
  /-- A valid outer input projects to a valid inner input whose honest witness is the
  projected witness. -/
  proj_complete : ∀ stmt w, inputO.rel stmt w →
    ∃ w', inputI.rel (lens.stmt.proj stmt) w' ∧
      witnessI (lens.stmt.proj stmt) w' = lens.wit.proj stmt (witnessO stmt w)
  /-- A compatible honest inner outcome on a valid input lifts to an honest outer outcome. -/
  lift_complete : ∀ stmt w, inputO.rel stmt w →
    ∀ (tr : Generic.Transcript roles protocol) (o : InnerOut tr) (t : InnerStmtOut tr.path),
      compat (lens.stmt.proj stmt) tr.path t → honestI ⟨tr, o, some t⟩ →
      honestO ⟨tr, lens.wit.lift stmt (witnessO stmt w) tr o, some (lens.stmt.lift stmt tr.path t)⟩

end Conditions

/-- An extractor lens preserves round-by-round knowledge soundness. Valid inner input witnesses
lift to valid outer ones. A compatible accepted outer output witness either projects to a valid
inner one, or lifts every inner input witness to a valid outer one. -/
structure ExtractorLens.IsKnowledgeSound {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0} {protocol : FreeM P Unit}
    {OuterIn : Type} {InnerIn : Type} {OuterStmtOut InnerStmtOut : Path protocol → Type}
    {OuterWitIn : OuterIn → Type} {InnerWitIn : InnerIn → Type}
    {OuterWitOut : OuterIn → Generic.Transcript roles protocol → Type}
    {InnerWitOut : InnerIn → Generic.Transcript roles protocol → Type}
    (lens : ExtractorLens roles protocol OuterIn InnerIn OuterStmtOut InnerStmtOut OuterWitIn
      InnerWitIn
      OuterWitOut InnerWitOut)
    (relInO : (stmt : OuterIn) → OuterWitIn stmt → Prop)
    (relInI : (stmt : InnerIn) → InnerWitIn stmt → Prop)
    (relOutO : (stmt : OuterIn) → (tr : Generic.Transcript roles protocol) → OuterStmtOut tr.path →
      OuterWitOut stmt tr → Prop)
    (relOutI : (stmt : InnerIn) → (tr : Generic.Transcript roles protocol) → InnerStmtOut tr.path →
      InnerWitOut stmt tr → Prop)
    (compat : InnerIn → (path : Path protocol) → InnerStmtOut path → Prop) : Prop where
  /-- A valid inner input witness lifts to a valid outer one. -/
  lift_knowledgeSound : ∀ stmt tr wo v,
    relInI (lens.stmt.proj stmt) v → relInO stmt (lens.witInLift stmt tr wo v)
  /-- An accepted outer output witness projects to a valid inner one, or every inner input
  witness lifts to a valid outer one. -/
  proj_knowledgeSound : ∀ stmt tr t wo,
    compat (lens.stmt.proj stmt) tr.path t →
    relOutO stmt tr (lens.stmt.lift stmt tr.path t) wo →
    relOutI (lens.stmt.proj stmt) tr t (lens.witOutProj stmt tr wo) ∨
      ∀ v, relInO stmt (lens.witInLift stmt tr wo v)

/-! ### Generic round-by-round transfers -/

section Generic

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {protocol : FreeM P Unit}
  {SO : Type} {SI : Type}

/-- Pull the state function `F` back along the statement map `proj`. The pulled-back state is true
on statements in the outer language. On other statements, it is the state of `F` at the
mapped statement. -/
def StateFunction.liftContext {outerLanguage : Set SO} {innerLanguage : Set SI}
    {accO : SO → Generic.Transcript roles protocol → Prop} {accI : SI → Generic.Transcript roles
      protocol → Prop}
    (proj : SO → SI)
    (hproj : ∀ x ∉ outerLanguage, proj x ∉ innerLanguage)
    (hacc : ∀ x tr, x ∉ outerLanguage → accO x tr → accI (proj x) tr)
    (F : StateFunction roles protocol SI innerLanguage accI) : StateFunction roles protocol SO
      outerLanguage accO where
  toFun pathPrefix history x := x ∉ outerLanguage → F.toFun pathPrefix history (proj x)
  emptyTranscript x h := by
    by_contra hlang
    exact hproj x hlang (F.emptyTranscript (proj x) (h hlang))
  proverMove pathPrefix history x ho h m := by
    simp only [not_imp] at h ⊢
    exact ⟨h.1, F.proverMove pathPrefix history (proj x) ho h.2 m⟩
  fullTranscript pathPrefix history x h hacc' := by
    simp only [not_imp] at h
    exact F.fullTranscript pathPrefix history (proj x) h.2 (hacc x _ h.1 hacc')

/-- Pull the knowledge state function `F` back along an extractor lens's maps. The pulled-back
intermediate witness carries a completed transcript and an outer output witness beside the
intermediate witness of `F`. The pulled-back state holds when the state of `F` holds, or when every
inner input witness lifts to a valid outer one. Nonempty inner witness types supply a witness to
lift in the second case even if inner extraction fails. -/
noncomputable def KnowledgeStateFunction.liftContext {WO : SO → Generic.Transcript roles protocol →
    Type}
    {WI : SI → Generic.Transcript roles protocol → Type} {WinO : SO → Type} {WinI : SI → Type}
    {relInO : (x : SO) → WinO x → Prop} {relInI : (y : SI) → WinI y → Prop}
    {validO : (x : SO) → (tr : Generic.Transcript roles protocol) → WO x tr → Prop}
    {validI : (y : SI) → (tr : Generic.Transcript roles protocol) → WI y tr → Prop}
    (proj : SO → SI) [∀ x, Nonempty (WinI (proj x))]
    (witOutProj : ∀ x tr, WO x tr → WI (proj x) tr)
    (witInLift : ∀ x tr, WO x tr → WinI (proj x) → WinO x)
    (hlift : ∀ x, ∀ tr wo v, relInI (proj x) v → relInO x (witInLift x tr wo v))
    (hvalid : ∀ x tr wo, validO x tr wo →
      validI (proj x) tr (witOutProj x tr wo) ∨ ∀ v, relInO x (witInLift x tr wo v))
    (F : KnowledgeStateFunction roles protocol SI WI WinI relInI validI) :
    KnowledgeStateFunction roles protocol SO WO WinO relInO validO where
  Witness x _ pathPrefix history := ((tr : Generic.Transcript roles protocol) × WO x tr) × F.Witness
    (proj x) pathPrefix history
  toFun x _ pathPrefix history w :=
    F.toFun (proj x) pathPrefix history w.2 ∨ ∀ v, relInO x (witInLift x w.1.1 w.1.2 v)
  extractRoot x w := some (witInLift x w.1.1 w.1.2 ((F.extractRoot (proj x) w.2).getD
    (Classical.arbitrary _)))
  extractStep x _ _ pathPrefix history m w := (w.1, F.extractStep (proj x) pathPrefix history m w.2)
  extractLeaf x pathPrefix history wo :=
    (⟨_, wo⟩, F.extractLeaf (proj x) pathPrefix history (witOutProj x _ wo))
  emptyTranscript x w h := by
    refine ⟨_, rfl, ?_⟩
    rcases h with hF | hs
    · obtain ⟨inner, he, hrel⟩ := F.emptyTranscript (proj x) w.2 hF
      rw [he, Option.getD_some]
      exact hlift x _ _ inner hrel
    · exact hs _
  proverMove pathPrefix history x ho m w h := h.imp (F.proverMove pathPrefix history (proj x)
    ho m w.2) id
  fullTranscript pathPrefix history x wo h := (hvalid x _ wo h).imp (F.fullTranscript pathPrefix
    history (proj x)
    _) id

/-- Round-by-round soundness pulls back along a statement map that sends statements outside
the outer input language to statements outside the inner input language. On these statements,
acceptance must imply acceptance of the projected statement. Both verifiers use the same draw
and error. -/
theorem rbrSoundness_liftContext {outerLanguage : Set SO} {innerLanguage : Set SI}
    {accO : SO → Generic.Transcript roles protocol → Prop} {accI : SI → Generic.Transcript roles
      protocol → Prop}
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp} {ε : ChallengeNode roles protocol →
      ℝ≥0∞}
    (proj : SO → SI)
    (hproj : ∀ x ∉ outerLanguage, proj x ∉ innerLanguage)
    (hacc : ∀ x tr, x ∉ outerLanguage → accO x tr → accI (proj x) tr)
    (h : rbrSoundness roles protocol innerLanguage accI draw ε) :
    rbrSoundness roles protocol outerLanguage accO draw ε := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F.liftContext proj hproj hacc, fun x hlang a next pathPrefix ho history => ?_⟩
  have hlangI := hproj x hlang
  simpa only [StateFunction.liftContext, hlang, not_false_eq_true, forall_const] using
    hF (proj x) hlangI a next pathPrefix ho history

/-- Round-by-round knowledge soundness pulls back along an extractor lens with the same draw
and error. Each projected statement needs a nonempty inner witness type: knowing that every
inner witness lifts to a valid outer witness otherwise need not give an outer witness. -/
theorem rbrKnowledgeSoundness_liftContext {WO : SO → Generic.Transcript roles protocol → Type}
    {WI : SI → Generic.Transcript roles protocol → Type} {WinO : SO → Type} {WinI : SI → Type}
    {relInO : (x : SO) → WinO x → Prop} {relInI : (y : SI) → WinI y → Prop}
    {validO : (x : SO) → (tr : Generic.Transcript roles protocol) → WO x tr → Prop}
    {validI : (y : SI) → (tr : Generic.Transcript roles protocol) → WI y tr → Prop}
    {draw : PrefixDraw roles ProbComp protocol} {ε : PrefixError roles protocol}
    (proj : SO → SI) [∀ x, Nonempty (WinI (proj x))]
    (witOutProj : ∀ x tr, WO x tr → WI (proj x) tr)
    (witInLift : ∀ x tr, WO x tr → WinI (proj x) → WinO x)
    (hlift : ∀ x, ∀ tr wo v, relInI (proj x) v → relInO x (witInLift x tr wo v))
    (hvalid : ∀ x tr wo, validO x tr wo →
      validI (proj x) tr (witOutProj x tr wo) ∨ ∀ v, relInO x (witInLift x tr wo v))
    (h : rbrKnowledgeSoundness roles protocol relInI validI draw ε) :
    rbrKnowledgeSoundness roles protocol relInO validO draw ε := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F.liftContext proj witOutProj witInLift hlift hvalid,
    fun x a next pathPrefix ho history => ?_⟩
  refine le_trans (MeasureTheory.measure_mono ?_) (hF (proj x) a next pathPrefix ho
    history)
  rintro m ⟨⟨c, wi⟩, hnot, hafter⟩
  simp only [KnowledgeStateFunction.liftContext, not_or] at hnot hafter
  exact ⟨wi, hnot.1, hafter.resolve_right hnot.2⟩

end Generic

/-! ### Probability lemmas -/

/-- An event of a mapped computation is bounded by an event of the computation that holds on
every possible preimage result. -/
theorem prEvent_map_le_of_support {α β : Type} (mx : ProbComp α) (f : α → β)
    (E : β → Prop) (E' : α → Prop) (h : ∀ a ∈ support mx, E (f a) → E' a) :
    Pr{let b ← f <$> mx}[E b] ≤ Pr{let a ← mx}[E' a] := by
  rw [prEvent_map]
  exact prEvent_mono_of_support mx _ _ h

/-- An event of a computation is bounded by an event of its mapping that holds on the image of
every possible result. -/
theorem prEvent_le_map_of_support {α β : Type} (mx : ProbComp α) (f : α → β)
    (E : β → Prop) (E' : α → Prop) (h : ∀ a ∈ support mx, E' a → E (f a)) :
    Pr{let a ← mx}[E' a] ≤ Pr{let b ← f <$> mx}[E b] := by
  rw [prEvent_map]
  exact prEvent_mono_of_support mx _ _ h

/-! ### Plain transfers -/

section Plain

variable {ι σ : Type} {ambient : OracleSpec ι} {protocol : Protocol}
  {OuterIn : Type} {InnerIn : Type} {OuterOut InnerOut : Path protocol → Type}

/-- The lifted decision accepts with positive probability exactly when the inner decision
accepts, at the projected statement, an output whose lift is in the outer output language. -/
theorem Verifier.validAcceptance_liftContext
    (lens : StatementLens protocol OuterIn InnerIn OuterOut InnerOut)
    (V : Verifier ambient protocol InnerIn InnerOut) (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : OuterIn) (tr : Generic.Transcript plainRoles protocol) (outerOutputLanguage : Set
      (OuterOut
      tr.path)) :
    (V.liftContext lens).validAcceptance impl stmt tr outerOutputLanguage ↔
      V.validAcceptance impl (lens.proj stmt) tr
        {t | lens.lift stmt tr.path t ∈ outerOutputLanguage} := by
  rw [Verifier.validAcceptance_iff_support, Verifier.validAcceptance_iff_support]
  simp only [Verifier.liftContext, OptionT.run_map, simulateQ_map, StateT.run_map,
    _root_.support_map, Set.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨state, t, final, ⟨⟨o, final'⟩, hmem, ho, rfl⟩, ht⟩
    obtain ⟨t', rfl, rfl⟩ := Option.map_eq_some_iff.mp ho
    exact ⟨state, t', final', hmem, ht⟩
  · rintro ⟨state, t, final, hmem, ht⟩
    exact ⟨state, _, final, ⟨⟨some t, final⟩, hmem, rfl, rfl⟩, ht⟩

/-- The verifier's context lens acts on the same decision after embedding it beside coins. -/
private theorem Verifier.liftContext_liftWorld_coins
    (lens : StatementLens protocol OuterIn InnerIn OuterOut InnerOut)
    (V : Verifier ambient protocol InnerIn InnerOut) :
    (V.liftContext lens).liftWorld (ambient := unifSpec + ambient) =
      (V.liftWorld (ambient := unifSpec + ambient)).liftContext lens := by
  unfold Verifier.liftWorld Verifier.liftContext
  congr 1
  funext stmt path view
  apply OptionT.ext
  simp only [OptionT.run_mk, OptionT.run_map, liftComp_map]

/-- Run the inner reduction on the projected input. The witness lens maps the prover output,
and the statement lens lifts each accepted output. -/
theorem Reduction.liftContext_runOutcome {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol : Protocol} {OuterIn : Type} {InnerIn : Type} {OuterWit : OuterIn → Type}
    {InnerWit : InnerIn → Type} {OuterStmtOut InnerStmtOut : Path protocol → Type}
    {OuterOut InnerOut : Generic.Transcript plainRoles protocol → Type}
    (lens : ContextLens plainRoles protocol OuterIn InnerIn OuterWit InnerWit OuterStmtOut
      InnerStmtOut
      OuterOut InnerOut)
    (R : Reduction ambient protocol InnerIn InnerWit InnerStmtOut InnerOut) (stmt : OuterIn)
    (wit : OuterWit stmt) :
    (R.liftContext lens).runOutcome stmt wit =
      (fun obs => ⟨obs.1, lens.wit.lift stmt wit obs.1 obs.2.1,
          obs.2.2.map (lens.stmt.lift stmt obs.1.path)⟩) <$>
        R.runOutcome (lens.stmt.proj stmt) (lens.wit.proj stmt wit) := by
  simp only [Reduction.runOutcome, Reduction.liftContext, Generic.Prover.liftContext,
    Verifier.runWithCoins_eq_reassocRight, Verifier.liftWorld_self,
    Verifier.liftContext_liftWorld_coins, Verifier.liftContext_run, Verifier.run_mapOutput,
    Functor.map_map, simulateQ_map]

/-- A verdict reachable through the world embedding is compatible with the original verifier. -/
theorem Verifier.Compatible.of_liftWorld_coins
    {V : Verifier ambient protocol InnerIn InnerOut} {stmt path t}
    (h : (V.liftWorld (ambient := unifSpec + ambient)).Compatible stmt path t) :
    V.Compatible stmt path t := by
  obtain ⟨view, hv⟩ := h
  refine ⟨view, ?_⟩
  change some t ∈ support (liftComp (V.decide stmt path view).run (unifSpec + ambient)) at hv
  exact mem_support_of_mem_support_liftComp _ _ _ hv

/-- Soundness lifts along a sound statement lens, at the same error. -/
theorem Verifier.liftContext_soundness
    (lens : StatementLens protocol OuterIn InnerIn OuterOut InnerOut)
    (V : Verifier ambient protocol InnerIn InnerOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    {outerLanguage : Set OuterIn} {innerLanguage : Set InnerIn}
    {outerOutputLanguage : (path : Path protocol) → Set (OuterOut path)}
    {innerOutputLanguage : (path : Path protocol) → Set (InnerOut path)}
    {ε : ℝ≥0∞}
    (hlens : lens.IsSound outerLanguage innerLanguage outerOutputLanguage innerOutputLanguage
      V.Compatible)
    (h : V.soundness oracle innerLanguage innerOutputLanguage ε) :
    (V.liftContext lens).soundness oracle outerLanguage outerOutputLanguage ε := by
  rw [Verifier.soundness_iff_soundnessUsing] at h ⊢
  intro ProverOut stmt hlang p
  have hlangI := hlens.proj_sound stmt hlang
  refine le_trans ?_ (h ProverOut (lens.proj stmt) hlangI p)
  rw [Verifier.liftContext_liftWorld_coins, Verifier.liftContext_run]
  dsimp only
  rw [OracleComp.reassocRight, simulateQ_map, StatefulOracle.experiment_map]
  refine prEvent_map_le_of_support _ _ _ _ fun obs hobs => ?_
  rintro ⟨t, ht, hout⟩
  obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp ht
  refine ⟨t', ht', hlens.lift_sound stmt _ t' hlang ?_ hout⟩
  let V' := V.liftWorld (ambient := unifSpec + ambient)
  have hstage := StatefulOracle.support_experiment_subset oracle
    (simulateQ QueryImpl.reassocRight (V'.run (lens.proj stmt) p)) hobs
  have hrun := support_simulateQ_subset QueryImpl.reassocRight (V'.run (lens.proj stmt) p) hstage
  have hc := V'.compatible_of_mem_support_run (lens.proj stmt) p hrun ht'
  exact Verifier.Compatible.of_liftWorld_coins (V := V) hc

/-- Completeness lifts along a complete context lens, at the same error. With `ε = 0` this is
the transfer of perfect completeness. -/
theorem Reduction.liftContext_completeness {OuterWit : OuterIn → Type} {InnerWit : InnerIn → Type}
    {OuterStmtOut InnerStmtOut : Path protocol → Type} {OuterO InnerO : Generic.Transcript
      plainRoles
      protocol → Type}
    (lens : ContextLens plainRoles protocol OuterIn InnerIn OuterWit InnerWit OuterStmtOut
      InnerStmtOut
      OuterO InnerO)
    (R : Reduction ambient protocol InnerIn InnerWit InnerStmtOut InnerO)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    {inputO : Relation OuterIn} {inputI : Relation InnerIn}
    {outputO : Relation.Family (Path protocol) OuterStmtOut}
    {outputI : Relation.Family (Path protocol) InnerStmtOut}
    {readStatementO : ∀ tr, OuterO tr → Option (OuterStmtOut tr.path)}
    {readStatementI : ∀ tr, InnerO tr → Option (InnerStmtOut tr.path)}
    {readWitnessO : ∀ obs : Outcome plainRoles protocol OuterO OuterStmtOut, ∀ t,
      obs.2.2 = some t → Option ((outputO (Generic.Transcript.path obs.1)).Witness t)}
    {readWitnessI : ∀ obs : Outcome plainRoles protocol InnerO InnerStmtOut, ∀ t,
      obs.2.2 = some t → Option ((outputI (Generic.Transcript.path obs.1)).Witness t)}
    {witnessO : ∀ stmt, inputO.Witness stmt → OuterWit stmt}
    {witnessI : ∀ stmt, inputI.Witness stmt → InnerWit stmt} {ε : ℝ≥0∞}
    (hlens : lens.IsComplete inputO inputI witnessO witnessI
      (OutputJudgement.ofOutcome outputO readStatementO
        readWitnessO).honest
      (OutputJudgement.ofOutcome outputI readStatementI
        readWitnessI).honest
      R.verifier.Compatible)
    (h : R.completeness oracle inputI outputI readStatementI readWitnessI
      witnessI ε) :
    (R.liftContext lens).completeness oracle inputO outputO readStatementO
      readWitnessO witnessO ε := by
  let : MeasurableSpace (Outcome plainRoles protocol OuterO OuterStmtOut) := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol InnerO InnerStmtOut) := ⊤
  intro stmt w hrel
  obtain ⟨w', hrel', hw'⟩ := hlens.proj_complete stmt w hrel
  have hI := h _ w' hrel'
  change 1 - ε ≤ 𝒟[oracle.experiment
    ((R.liftContext lens).runOutcome stmt (witnessO stmt w))] _
  change 1 - ε ≤ 𝒟[oracle.experiment
    (R.runOutcome (lens.stmt.proj stmt) (witnessI _ w'))] _ at hI
  rw [hw'] at hI
  rw [Reduction.liftContext_runOutcome, StatefulOracle.experiment_map]
  rw [← prEvent_eq_evalDist_of_discrete] at hI ⊢
  refine le_trans hI (prEvent_le_map_of_support _ _ _ _ fun obs hobs hhon => ?_)
  obtain ⟨tr, o, verdict⟩ := obs
  cases verdict with
  | none =>
    obtain ⟨t, ht, _⟩ := hhon
    exact absurd ht (by simp [OutputJudgement.ofOutcome])
  | some t =>
    refine hlens.lift_complete stmt w hrel tr o t ?_ hhon
    have hs := StatefulOracle.support_experiment_subset _ _ hobs
    rw [Reduction.runOutcome, R.verifier.runWithCoins_eq_reassocRight _ _
      (OracleSpec.SubSpec.identity ambient), Verifier.liftWorld_self] at hs
    exact Verifier.Compatible.of_liftWorld_coins
      (Verifier.compatible_of_mem_support_run _ _ _ (support_simulateQ_subset _ _ hs) rfl)

/-- Round-by-round soundness lifts along a sound statement lens, with the same draw and
error. -/
theorem Verifier.liftContext_rbrSoundness [Nonempty σ]
    (lens : StatementLens protocol OuterIn InnerIn OuterOut InnerOut)
    (V : Verifier ambient protocol InnerIn InnerOut) (impl : QueryImpl ambient (StateT σ ProbComp))
    {outerLanguage : Set OuterIn} {innerLanguage : Set InnerIn}
    {outerOutputLanguage : (path : Path protocol) → Set (OuterOut path)}
    {innerOutputLanguage : (path : Path protocol) → Set (InnerOut path)}
    {draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp}
    {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
    (hlens : lens.IsSound outerLanguage innerLanguage outerOutputLanguage innerOutputLanguage
      V.Compatible)
    (h : V.rbrSoundness impl innerLanguage innerOutputLanguage draw ε) :
    (V.liftContext lens).rbrSoundness impl outerLanguage outerOutputLanguage draw ε := by
  refine rbrSoundness_liftContext lens.proj hlens.proj_sound (fun x tr hlang hacc => ?_) h
  rw [Verifier.validAcceptance_liftContext, Verifier.validAcceptance_iff_support] at hacc
  rw [Verifier.validAcceptance_iff_support]
  obtain ⟨state, t, final, hmem, hout⟩ := hacc
  exact ⟨state, t, final, hmem, hlens.lift_sound x _ t hlang
    (V.compatible_of_mem_support_simulateQ impl _ tr hmem) hout⟩

/-- Round-by-round knowledge soundness lifts along a knowledge-sound extractor lens, with the
same draw and error. The inner input witness type at each projected statement is nonempty so that
the lens's second disjunct, which makes every lifted inner witness valid, supplies an outer
witness. -/
theorem Verifier.liftContext_rbrKnowledgeSoundness [Nonempty σ]
    {OuterWitIn : OuterIn → Type} {InnerWitIn : InnerIn → Type}
    {OuterWitOut : OuterIn → Generic.Transcript plainRoles protocol → Type}
    {InnerWitOut : InnerIn → Generic.Transcript plainRoles protocol → Type}
    (lens : ExtractorLens plainRoles protocol OuterIn InnerIn OuterOut InnerOut OuterWitIn
      InnerWitIn
      OuterWitOut InnerWitOut)
    [∀ stmt, Nonempty (InnerWitIn (lens.stmt.proj stmt))]
    (V : Verifier ambient protocol InnerIn InnerOut) (impl : QueryImpl ambient (StateT σ ProbComp))
    {relInO : (stmt : OuterIn) → OuterWitIn stmt → Prop}
    {relInI : (stmt : InnerIn) → InnerWitIn stmt → Prop}
    {relOutO : (stmt : OuterIn) → (tr : Generic.Transcript plainRoles protocol) → OuterOut tr.path →
      OuterWitOut stmt tr → Prop}
    {relOutI : (stmt : InnerIn) → (tr : Generic.Transcript plainRoles protocol) → InnerOut tr.path →
      InnerWitOut stmt tr → Prop}
    {draw : PrefixDraw plainRoles ProbComp protocol} {ε : PrefixError plainRoles protocol}
    (hlens : lens.IsKnowledgeSound relInO relInI relOutO relOutI
      V.Compatible)
    (h : V.rbrKnowledgeSoundness impl relInI relOutI draw ε) :
    (V.liftContext lens.stmt).rbrKnowledgeSoundness impl relInO relOutO draw ε := by
  refine rbrKnowledgeSoundness_liftContext lens.stmt.proj lens.witOutProj lens.witInLift
    hlens.lift_knowledgeSound (fun x tr wo hacc => ?_) h
  rw [Verifier.validAcceptance_liftContext, Verifier.validAcceptance_iff_support] at hacc
  obtain ⟨state, t, final, hmem, hout⟩ := hacc
  refine (hlens.proj_knowledgeSound x tr t wo
    (V.compatible_of_mem_support_simulateQ impl _ tr hmem) hout).imp (fun hI => ?_) id
  rw [Verifier.validAcceptance_iff_support]
  exact ⟨state, t, final, hmem, hI⟩

end Plain

end Interactive
