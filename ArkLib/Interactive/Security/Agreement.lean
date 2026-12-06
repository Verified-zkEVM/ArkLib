/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Soundness
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeSoundness
public import ArkLib.Interactive.Security.KnowledgeSoundness
public import ArkLib.Interactive.Security.Completeness

/-!
# Agreeing oracle verifiers

Two oracle verifiers may be written differently but decide the same way. This file shows that
such verifiers satisfy the same security notions, so a proof can replace a verifier by a simpler
one that agrees with it.

Classical runs put the coin slot before the world and challenge slots. The verifier accesses
the world through its oracle embedding. Here both verifiers have the world spec, so they use
the identity embedding.

* `OracleVerifier.Agrees V V'`: on every completed run, the two decisions are the same program in
  every lawful monad and the output oracle data agree. The input and message oracles are answered
  from the actual data, and ambient queries by any implementation.
* Agreeing verifiers have equal runs against every prover, equal extraction games and the same
  `validAcceptance`. Every security notion of the classical model therefore holds for one exactly
  when it holds for the other.
* Two verifiers agree when their decisions are equal programs and their output oracle data
  agree (`Agrees.of_decide_eq`).

The second part transports oracle verifiers, challenge oracles, errors and witness families along
an equality of oracle protocols, and shows that the transport keeps the run and the security
notions.

Agreement compares results, not query traces: two agreeing decisions may make different queries to
the input and message oracles. Equal decision programs with agreeing output oracle data, as in
`Agrees.of_decide_eq`, also give equal logged runs (`runWithLog_eq_of_decide_eq`).
-/

@[expose] public section

universe vDraw

namespace Interactive.OracleVerifier
open scoped ENNReal
open PFunctor FreeM Interaction.TwoParty.Lens Oracle OracleComp OracleSpec

/-! ## Agreement -/

section Agree
variable {ι : Type} {StmtIn : Type} {ambient : OracleSpec.{0, 0} ι}
  {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}

/-- Two oracle verifiers on the same tree agree on every completed run: their decisions, with the
input and path oracles answered from the actual data and ambient queries answered in any lawful
monad, are the same program, and their output data agree. -/
def Agrees (V V' : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) :
    Prop :=
  ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : Generic.Transcript oracleRoles protocol),
    (∀ (m : Type → Type) [Monad m] [LawfulMonad m] (amb : QueryImpl ambient m),
      simulateQ (QueryImpl.addLift (r := m) amb ((pathBundle inputOracles protocol tr.path).answer
          (data, oracleMessages protocol tr)))
          (V.decide stmt _ (toView protocol tr)).run =
        simulateQ (QueryImpl.addLift (r := m) amb ((pathBundle inputOracles protocol tr.path).answer
          (data, oracleMessages protocol tr)))
          (V'.decide stmt _ (toView protocol tr)).run) ∧
    (V.outputMap stmt _ (toView protocol tr)).f (data, oracleMessages protocol tr) =
      (V'.outputMap stmt _ (toView protocol tr)).f (data, oracleMessages protocol tr)

variable {V V' : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles}

/-- Verifiers whose decisions on every completed run are the same program, and whose output data
agree, agree. -/
theorem Agrees.of_decide_eq
    (hd : ∀ (stmt : StmtIn) (tr : Generic.Transcript oracleRoles protocol),
      V.decide stmt _ (toView protocol tr) = V'.decide stmt _ (toView protocol tr))
    (ho : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : Generic.Transcript oracleRoles
      protocol),
      (V.outputMap stmt _ (toView protocol tr)).f (data, oracleMessages protocol tr) =
        (V'.outputMap stmt _ (toView protocol tr)).f (data, oracleMessages protocol tr)) :
    Agrees V V' := fun stmt data tr =>
  ⟨fun _ _ _ _ => by rw [hd], ho stmt data tr⟩

end Agree

section Run
variable {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}
  {V V' : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles}

/-- Agreeing verifiers have equal runs against every prover. -/
theorem Agrees.run_eq (h : Agrees V V') (stmt : StmtIn) (data : inputOracles.Data)
    {ProverOut : Generic.Transcript oracleRoles protocol → Type} (p : Generic.Prover oracleRoles
      ambient protocol
      ProverOut) :
    V.run stmt data p = V'.run stmt data p := by
  simp only [OracleVerifier.run_eq]
  refine bind_congr fun r => ?_
  obtain ⟨d, o⟩ := h stmt data r.1
  rw [d, o]

/-- Agreeing verifiers have equal runs against provers that use private coins. -/
theorem Agrees.runWithCoins_eq (h : Agrees V V') (stmt : StmtIn) (data : inputOracles.Data)
    {ProverOut : Generic.Transcript oracleRoles protocol → Type} (p : Generic.Prover oracleRoles
      (unifSpec + ambient) protocol ProverOut) :
    V.runWithCoins stmt data p = V'.runWithCoins stmt data p := by
  simp only [OracleVerifier.runWithCoins_eq, liftWorld_self]
  refine bind_congr fun r => ?_
  obtain ⟨d, o⟩ := h stmt data r.1
  rw [d, o]

end Run

section Classical
variable {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}
  {V V' : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles}

/-- Verifiers whose decisions on every completed run are the same program, and whose output data
agree, have equal runs against the same prover with private coins. They return the same outcome,
prover world log and decision log before routing. Returning the full decision log in
`OracleVerifier.runWithLog` requires small input indices and query types. -/
theorem runWithLog_eq_of_decide_eq {protocol : OracleProtocol}
    {StmtOut : Path protocol → Type} {outputOracles : Path protocol → OracleBundle}
    {inputOracles : OracleBundle}
    {V V' : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles}
    (hd : ∀ (stmt : StmtIn) (tr : Generic.Transcript oracleRoles protocol),
      V.decide stmt _ (toView protocol tr) = V'.decide stmt _ (toView protocol tr))
    (ho : ∀ (stmt : StmtIn) (data : inputOracles.Data) (tr : Generic.Transcript oracleRoles
      protocol),
      (V.outputMap stmt _ (toView protocol tr)).f (data, oracleMessages protocol tr) =
        (V'.outputMap stmt _ (toView protocol tr)).f (data, oracleMessages protocol tr))
    (stmt : StmtIn) (data : inputOracles.Data) {ProverOut : Generic.Transcript oracleRoles protocol
      → Type}
    (p : Generic.Prover oracleRoles (unifSpec + ambient) protocol ProverOut) :
    V.runWithLog stmt data p = V'.runWithLog stmt data p := by
  simp only [runWithLog_eq]
  refine bind_congr fun r => ?_
  rw [hd, ho]

/-- Agreeing verifiers accept validly at the same statements and transcripts. -/
theorem Agrees.validAcceptance_iff (h : Agrees V V')
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn × inputOracles.Data) (tr : Generic.Transcript oracleRoles protocol)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles tr.path)) :
    V.validAcceptance impl stmt tr outputLanguage
      ↔ V'.validAcceptance impl stmt tr outputLanguage := by
  obtain ⟨d, o⟩ := h stmt.1 stmt.2 tr
  simp only [OracleVerifier.validAcceptance, d, o]

/-- Agreeing verifiers have equal extraction games, for every extractor, prover and family of
output witnesses. -/
theorem Agrees.extractionGame_eq (h : Agrees V V') {ProverOut WitOut : Generic.Transcript
    oracleRoles
    protocol → Type}
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut)
      (StmtOut := OracleVerifier.Output StmtOut outputOracles))
    (E : Extractor.OracleStraightLine ambient protocol WitIn WitOut)
    (stmt : StmtIn × inputOracles.Data) (p : Generic.Prover oracleRoles (unifSpec + ambient)
      protocol ProverOut) :
    V.extractionGame readOut E stmt p = V'.extractionGame readOut E stmt p := by
  simp only [OracleVerifier.extractionGame, liftWorld_self, runWithAmbientLog_eq, bind_assoc]
  refine bind_congr (m := OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol)))
    fun x => ?_
  obtain ⟨d, o⟩ := h stmt.1 stmt.2 x.1.1
  rw [d, o]

variable {σ : Type}

/-- Agreeing verifiers have the same classical model. -/
theorem Agrees.classicalModel_eq (h : Agrees V V') {ProverOut : Generic.Transcript oracleRoles
    protocol →
    Type}
    [MeasurableSpace (StmtIn × inputOracles.Data)]
    [MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles))]
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol)) :
    V.classicalModel (ProverOut := ProverOut) oracle = V'.classicalModel oracle := by
  simp only [OracleVerifier.classicalModel, h.runWithCoins_eq]

/-- Agreeing verifiers are knowledge sound together in the classical straight-line interface, for
every family of output witnesses. -/
theorem Agrees.knowledgeSoundness_iff (h : Agrees V V') {ProverOut WitOut : Generic.Transcript
    oracleRoles
    protocol → Type}
    [MeasurableSpace (StmtIn × inputOracles.Data)] [DiscreteMeasurableSpace
      (StmtIn × inputOracles.Data)]
    [mObs : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles))]
    [DiscreteMeasurableSpace (Outcome oracleRoles protocol ProverOut
      (OracleVerifier.Output StmtOut outputOracles))]
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : Relation (StmtIn × inputOracles.Data))
    (outputRelation : Relation.Family (Path protocol) (OracleVerifier.Output StmtOut
      outputOracles))
    [mWit : ∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)]
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      outputRelation)
    (ε : ℝ≥0∞) :
    V.classicalKnowledgeSoundness oracle inputRelation outputRelation D ε ↔
      V'.classicalKnowledgeSoundness oracle inputRelation outputRelation D ε := by
  unfold OracleVerifier.classicalKnowledgeSoundness AdversaryModel.knowledgeSoundness
  apply exists_congr
  intro E
  change Extractor.OracleStraightLine ambient protocol inputRelation.Witness WitOut at E
  simp only [OracleVerifier.classicalStraightLine, OracleVerifier.classicalModel,
    AdversaryModel.knowledgeSoundnessWith_ofFamily_iff, h.runWithCoins_eq, h.extractionGame_eq]

/-- Agreeing verifiers are sound together. -/
theorem Agrees.soundness_iff (h : Agrees V V') {ProverOut : Generic.Transcript oracleRoles protocol
    → Type}
    [MeasurableSpace (StmtIn × inputOracles.Data)]
    [DiscreteMeasurableSpace (StmtIn × inputOracles.Data)]
    [mObs : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles))]
    [DiscreteMeasurableSpace (Outcome oracleRoles protocol ProverOut
      (OracleVerifier.Output StmtOut outputOracles))]
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : (path : Path protocol) →
      Set (OracleVerifier.Output StmtOut outputOracles path))
    (verdict : (obs : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles)) →
      Option (OracleVerifier.Output StmtOut outputOracles (Generic.Transcript.path obs.1)))
    (ε : ℝ≥0∞) :
    (V.classicalModel oracle).soundness inputLanguage outputLanguage
        (fun obs => Generic.Transcript.path obs.1) verdict ε ↔
      (V'.classicalModel oracle).soundness inputLanguage outputLanguage
        (fun obs => Generic.Transcript.path obs.1) verdict ε := by
  rw [h.classicalModel_eq]

/-- Agreeing verifiers are complete together, for the same honest prover family `honestProver`. -/
theorem Agrees.completeness_iff (h : Agrees V V') {ProverOut : Generic.Transcript oracleRoles
    protocol →
    Type}
    [mObs : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles))]
    [DiscreteMeasurableSpace (Outcome oracleRoles protocol ProverOut
      (OracleVerifier.Output StmtOut outputOracles))]
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (inputRelation : Relation (StmtIn × inputOracles.Data))
    (outputRelation : Relation.Family (Path protocol) (OracleVerifier.Output StmtOut
      outputOracles))
    (J : OutputJudgement (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
      outputOracles)) outputRelation)
    (honestProver : ∀ stmt, inputRelation.Witness stmt → Generic.Prover oracleRoles (unifSpec +
      ambient)
      protocol ProverOut)
    (ε : ℝ≥0∞) :
    completeness inputRelation outputRelation J
      (fun stmt w => 𝒟[oracle.experiment
        (V.runWithCoins stmt.1 stmt.2 (honestProver stmt w))]) ε ↔
    completeness inputRelation outputRelation J
      (fun stmt w => 𝒟[oracle.experiment
        (V'.runWithCoins stmt.1 stmt.2 (honestProver stmt w))]) ε := by
  simp only [h.runWithCoins_eq]

/-- Agreeing verifiers have the same valid-acceptance predicate. -/
theorem Agrees.validAcceptance_eq (h : Agrees V V')
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (outputLanguage : (stmt : StmtIn × inputOracles.Data) → (tr : Generic.Transcript oracleRoles
      protocol) →
      Set (OracleVerifier.Output StmtOut outputOracles tr.path)) :
    (fun stmt tr => V.validAcceptance impl stmt tr (outputLanguage stmt tr)) =
      (fun stmt tr => V'.validAcceptance impl stmt tr (outputLanguage stmt tr)) := by
  funext stmt tr
  exact propext (h.validAcceptance_iff impl stmt tr _)

/-- Agreeing verifiers are round-by-round sound together. -/
theorem Agrees.rbrSoundness_iff [Nonempty σ] (h : Agrees V V')
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : (path : Path protocol) →
      Set (OracleVerifier.Output StmtOut outputOracles path))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    V.rbrSoundness impl inputLanguage outputLanguage draw ε ↔ V'.rbrSoundness impl inputLanguage
      outputLanguage draw ε := by
  have eq : (fun stmt tr => V.validAcceptance impl stmt tr
      (outputLanguage tr.path)) =
      (fun stmt tr => V'.validAcceptance impl stmt tr
        (outputLanguage tr.path)) :=
    funext fun stmt => funext fun tr =>
      propext (h.validAcceptance_iff impl stmt tr _)
  unfold OracleVerifier.rbrSoundness
  rw [eq]

/-- Agreeing verifiers are round-by-round knowledge sound together, for every family of output
witnesses and every statement-and-transcript-indexed output relation. -/
theorem Agrees.rbrKnowledgeSoundness_iff [Nonempty σ] (h : Agrees V V')
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → Generic.Transcript oracleRoles protocol → Type}
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : Generic.Transcript oracleRoles protocol) →
      OracleVerifier.Output StmtOut outputOracles tr.path → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol) (ε : PrefixError oracleRoles protocol) :
    V.rbrKnowledgeSoundness impl relIn relOut draw ε ↔
      V'.rbrKnowledgeSoundness impl relIn relOut draw ε := by
  have eq : (fun stmt tr wit => V.validAcceptance impl stmt tr {t | relOut stmt tr t wit}) =
      (fun stmt tr wit => V'.validAcceptance impl stmt tr {t | relOut stmt tr t wit}) :=
    funext fun stmt => funext fun tr => funext fun _ =>
      propext (h.validAcceptance_iff impl stmt tr _)
  unfold OracleVerifier.rbrKnowledgeSoundness
  rw [eq]

end Classical

/-! ## Transport along a tree equality -/

section Cast
variable {ι : Type} {StmtIn : Type} {ambient : OracleSpec.{0, 0} ι}
  {protocol protocol' : OracleProtocol} {StmtOut : Path protocol → Type}
  {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}

/-- Transport a verifier to an equal tree, reindexing its output statements, oracle indices,
carriers and interfaces along the same path equality. -/
def cast (e : protocol' = protocol)
    (V : OracleVerifier ambient protocol' StmtIn (fun path => StmtOut (e ▸ path)) inputOracles
      (fun path => outputOracles (e ▸ path))) :
    OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles :=
  _root_.cast (by subst e; rfl) V

/-- With constant output statements and bundles, verifier transport is ordinary equality
substitution.
The constant specialization is needed because ordinary substitution keeps the output carriers
fixed while changing the tree. -/
theorem cast_const {StmtOut : Type} {outputOracles : OracleBundle} (e : protocol' = protocol)
    (V : OracleVerifier ambient protocol' StmtIn (fun _ => StmtOut) inputOracles
      (fun _ => outputOracles)) :
    V.cast (StmtOut := fun _ => StmtOut) (outputOracles := fun _ => outputOracles) e = e ▸ V := by
  subst e; rfl

/-- Transporting a verifier along a tree equality does not change its decision on corresponding
transcripts. -/
theorem decide_cast (e : protocol' = protocol)
    (V : OracleVerifier ambient protocol' StmtIn (fun path => StmtOut (e ▸ path)) inputOracles
      (fun path => outputOracles (e ▸ path)))
    (stmt : StmtIn)
    (tr : Generic.Transcript oracleRoles protocol) (tr' : Generic.Transcript oracleRoles protocol')
      (htr : HEq tr
      tr') :
    HEq ((V.cast e).decide stmt _ (toView protocol tr))
      (V.decide stmt _ (toView protocol' tr')) := by
  subst e; cases eq_of_heq htr; rfl

/-- Transporting a verifier along a tree equality does not change its interpreted decision on
corresponding transcripts. -/
theorem simulateQ_decide_cast (e : protocol' = protocol)
    (V : OracleVerifier ambient protocol' StmtIn (fun path' => StmtOut (e ▸ path')) inputOracles
      (fun path' => outputOracles (e ▸ path')))
    (stmt : StmtIn) (data : inputOracles.Data) (tr : Generic.Transcript oracleRoles protocol)
      (tr' : Generic.Transcript oracleRoles
      protocol')
    (htr : HEq tr tr') (m : Type → Type) [Monad m] [LawfulMonad m]
    (amb : QueryImpl ambient m) :
    HEq (simulateQ (QueryImpl.addLift (r := m) amb
      ((pathBundle inputOracles protocol tr.path).answer (data, oracleMessages protocol tr)))
        ((V.cast e).decide stmt _ (toView protocol tr)).run)
      (simulateQ (QueryImpl.addLift (r := m) amb
        ((pathBundle inputOracles protocol' tr'.path).answer (data, oracleMessages protocol' tr')))
        (V.decide stmt _ (toView protocol' tr')).run) := by
  subst e; cases eq_of_heq htr; rfl

/-- Transporting a verifier along a tree equality preserves its output data. Heterogeneous
equality compares the data in the corresponding path-dependent output carriers. -/
theorem outputMap_cast (e : protocol' = protocol)
    (V : OracleVerifier ambient protocol' StmtIn (fun path => StmtOut (e ▸ path)) inputOracles
      (fun path => outputOracles (e ▸ path)))
    (stmt : StmtIn)
    (data : inputOracles.Data) (tr : Generic.Transcript oracleRoles protocol) (tr' :
      Generic.Transcript oracleRoles
      protocol')
    (htr : HEq tr tr') :
    HEq (((V.cast e).outputMap stmt _
      (toView protocol tr)).f (data, oracleMessages protocol tr))
      ((V.outputMap stmt _ (toView protocol' tr')).f (data, oracleMessages protocol' tr')) := by
  subst e; cases eq_of_heq htr; rfl

/-- A constant error is unchanged by transport along a tree equality. -/
theorem eqRec_const (e : protocol' = protocol) (x : ℝ≥0∞) :
    (e ▸ fun _ : ChallengeNode oracleRoles protocol' => x) = fun _ : ChallengeNode oracleRoles
      protocol => x := by
  subst e; rfl

/-- Lifting a node-indexed draw to full prefixes commutes with tree transport. -/
theorem prefixDraw_ofNodes_cast {m : Type → Type vDraw} [Functor m] (e : protocol' = protocol)
    (draw : QueryImpl (challengeSpec oracleRoles protocol') m) :
    @Eq (PrefixDraw oracleRoles m protocol)
      (fun {a next} => e ▸ (@PrefixDraw.ofNodes _ oracleRoles m _ protocol' draw a next))
      (@PrefixDraw.ofNodes _ oracleRoles m _ protocol (e ▸ draw)) := by
  subst e; rfl

/-- Reading a node-indexed draw through the verifier's view commutes with tree transport. -/
theorem prefixDraw_ofNodesView_cast {m : Type → Type vDraw} [Functor m] (e : protocol' = protocol)
    (draw : QueryImpl (challengeSpec oracleRoles protocol') m) :
    @Eq (PrefixDraw viewRoles m protocol)
      (fun {a next} => e ▸ (PrefixDraw.ofNodesView (protocol := protocol') draw (a := a)
        (next := next)))
      (PrefixDraw.ofNodesView (protocol := protocol)
        (e ▸ draw : QueryImpl (challengeSpec oracleRoles protocol) m)) := by
  subst e; rfl

/-- Lifting a node-indexed error to full prefixes commutes with tree transport. -/
theorem prefixError_ofNodes_cast (e : protocol' = protocol) (ε : ChallengeNode oracleRoles
    protocol' → ℝ≥0∞) :
    @Eq (PrefixError oracleRoles protocol)
      (fun {a next} => e ▸ (@PrefixError.ofNodes _ oracleRoles protocol' ε a next))
      (@PrefixError.ofNodes _ oracleRoles protocol (e ▸ ε)) := by
  subst e; rfl

end Cast

section RunCast
variable {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι}
  {protocol protocol' : OracleProtocol} {StmtOut : Path protocol → Type}
  {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}

/-- Transporting a constant output language changes only its path type. -/
theorem outputLanguage_cast {T : Type} (e : protocol' = protocol) (language : Set T) :
    (e ▸ (fun _ : Path protocol' => language)) = (fun _ : Path protocol => language) := by
  subst e
  rfl

/-- Transporting a verifier and a challenge reindexing along a tree equality, and the prover back,
gives the same finalized program when the two finalizations agree on corresponding outcomes.
The prover's output family may also depend on its transcript. -/
theorem run_cast {κ X : Type} {spec : OracleSpec κ} (e : protocol' = protocol)
    (V : OracleVerifier ambient protocol' StmtIn (fun path => StmtOut (e ▸ path)) inputOracles
      (fun path => outputOracles (e ▸ path)))
    (impl : QueryImpl (ambient + challengeSpec oracleRoles protocol') (OracleComp spec))
    {ProverOut : Generic.Transcript oracleRoles protocol → Type}
    (f : Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles) → X)
    (g : Outcome oracleRoles protocol' (fun tr => ProverOut (e ▸ tr))
      (fun path => OracleVerifier.Output StmtOut outputOracles (e ▸ path)) → X)
    (hfg : ∀ tr out verdict,
      f ⟨e ▸ tr, out, _root_.cast (by subst e; rfl) verdict⟩ = g ⟨tr, out, verdict⟩)
    (stmt : StmtIn) (data : inputOracles.Data) (p : Generic.Prover oracleRoles ambient protocol
      ProverOut) :
    simulateQ (e ▸ impl) (f <$> (V.cast e).run stmt data p) =
      simulateQ impl (g <$> V.run stmt data (_root_.cast (by subst e; rfl) p)) := by
  subst e
  have : f = g := funext fun ⟨tr, out, verdict⟩ => hfg tr out verdict
  subst this; rfl

end RunCast

section ClassicalCast
variable {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι}
  {protocol protocol' : OracleProtocol} {StmtOut : Path protocol → Type}
  {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}

/-- Challenge oracles on equal trees are equal when they agree on corresponding nodes. -/
theorem queryImpl_eq_cast (e : protocol' = protocol) (f : QueryImpl (challengeSpec oracleRoles
    protocol) ProbComp)
    (g : QueryImpl (challengeSpec oracleRoles protocol') ProbComp)
    (h : ∀ c c', HEq c c' → HEq (f c) (g c')) : f = e ▸ g := by
  subst e; exact QueryImpl.ext fun c => eq_of_heq (h c c HEq.rfl)

/-- Transporting a verifier and its challenge oracle along a tree equality preserves soundness,
for every prover output family. -/
theorem soundness_cast (e : protocol' = protocol)
    (V : OracleVerifier ambient protocol' StmtIn (fun path => StmtOut (e ▸ path)) inputOracles
      (fun path => outputOracles (e ▸ path)))
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol'))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : (path : Path protocol) →
      Set (OracleVerifier.Output StmtOut outputOracles path))
    (ε : ℝ≥0∞) :
    (∀ ProverOut : Generic.Transcript oracleRoles protocol → Type,
      letI : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
      letI : MeasurableSpace (Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut
        outputOracles)) := ⊤
      ((V.cast e).classicalModel (ProverOut := ProverOut) (e ▸ oracle)).soundness
        inputLanguage outputLanguage (fun obs => Generic.Transcript.path obs.1) (fun obs => obs.2.2)
          ε) ↔
    (∀ ProverOut : Generic.Transcript oracleRoles protocol' → Type,
      letI : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
      letI : MeasurableSpace (Outcome oracleRoles protocol' ProverOut
        (fun path => OracleVerifier.Output StmtOut outputOracles (e ▸ path))) := ⊤
      (V.classicalModel (ProverOut := ProverOut) oracle).soundness inputLanguage
        (_root_.cast (by subst e; rfl) outputLanguage :
        (path : Path protocol') → Set (OracleVerifier.Output StmtOut outputOracles (e ▸ path)))
        (fun obs => Generic.Transcript.path obs.1) (fun obs => obs.2.2) ε) := by
  subst e; exact Iff.rfl

/-- Transporting a verifier, its challenge oracle and its error along a tree equality preserves
round-by-round soundness. -/
theorem rbrSoundness_cast [Nonempty σ] (e : protocol' = protocol)
    (V : OracleVerifier ambient protocol' StmtIn (fun path => StmtOut (e ▸ path)) inputOracles
      (fun path => outputOracles (e ▸ path)))
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : (path : Path protocol) →
      Set (OracleVerifier.Output StmtOut outputOracles path))
    (draw : QueryImpl (challengeSpec oracleRoles protocol') ProbComp)
    (ε : ChallengeNode oracleRoles protocol' → ℝ≥0∞) :
    (V.cast e).rbrSoundness impl inputLanguage outputLanguage (e ▸ draw) (e ▸ ε) ↔
      V.rbrSoundness impl inputLanguage (_root_.cast (by subst e; rfl) outputLanguage :
        (path : Path protocol') → Set (OracleVerifier.Output StmtOut outputOracles (e ▸ path)))
      draw ε := by
  subst e; exact Iff.rfl

/-- Transporting a verifier, its prefix-dependent challenge sampler and its error along a tree
equality preserves round-by-round knowledge soundness. Input witnesses depend on statements;
output witnesses and their relations depend on statements and completed transcripts. -/
theorem rbrKnowledgeSoundness_cast [Nonempty σ] (e : protocol' = protocol)
    (V : OracleVerifier ambient protocol' StmtIn (fun path => StmtOut (e ▸ path)) inputOracles
      (fun path => outputOracles (e ▸ path)))
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → Generic.Transcript oracleRoles protocol → Type}
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : Generic.Transcript oracleRoles protocol) →
      OracleVerifier.Output StmtOut outputOracles tr.path → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol') (ε : PrefixError oracleRoles protocol') :
    (V.cast e).rbrKnowledgeSoundness
        impl relIn relOut (e ▸ draw) (e ▸ ε) ↔
      V.rbrKnowledgeSoundness
        impl relIn (W := fun stmt tr => W stmt (e ▸ tr))
        (fun stmt tr out wit =>
          relOut stmt (e ▸ tr) (_root_.cast (by subst e; rfl) out) wit) draw ε := by
  subst e; rfl

end ClassicalCast

end Interactive.OracleVerifier
