/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound

/-! State-restoration tests for witness decoding that can fail or use completed challenges.

Output statement types and output relations are plain since the PR that made verifier outputs
plain. The output relations below were constant in the path and are now plain relations. In
`Branch`, the output statement type used to depend on the prover's Boolean (`Unit` after `true`,
`Empty` after `false`). It is now the tagged type `(b : Bool) × BranchTarget b`, which keeps the
same runs: the `true` branch accepts with `⟨true, ()⟩`, and the `false` branch has no statement
to accept. A new example checks that the tag of the accepted statement is the path's Boolean. -/

namespace Interactive.Tests.SRWitness

open PFunctor FreeM OracleComp OracleSpec Oracle MeasureTheory
open scoped ENNReal

private abbrev s := Protocol.done

private def verifier : Verifier emptySpec s Unit Bool where
  decide _ _ _ := pure true

private abbrev output : Relation Bool where
  Witness t := if t then Bool else Empty
  rel t w := match t, w with
    | true, b => b = true
    | false, e => nomatch e

private def decode (_ : Unit) (path : Path s) (_ : PlainView s path) :
    (t : Bool) → Bool → Option (output.Witness t)
  | false, _ => none
  | true, b => some b

private def judgement :=
  SROutcome.outputJudgement (ambient := emptySpec) output (fun _ => some true) decode

private def obs (t b : Bool) : SROutcome emptySpec Unit s (fun _ _ => Bool) Bool :=
  ⟨(), (), ⟨(), rfl⟩, b, some t, [], []⟩

/-- Decoding returns `none` when the verifier accepts a statement with an empty witness type. -/
example : judgement.witness (obs false true) false rfl = none := rfl

private def prover (b : Bool) : SRProver emptySpec Unit s (fun _ _ => Bool) :=
  pure ⟨(), (), b⟩

private def failExtract : SRExtractor emptySpec Unit s (fun _ => Unit) (fun _ _ => Unit) :=
  .ofDeterministic fun _ _ _ => none

private def world : StatefulOracle unifSpec emptySpec := .ofStateless ⟨fun q => nomatch q⟩

private instance : Nonempty world.State := ⟨PUnit.unit⟩

private instance (q : ChallengeNode plainRoles s) : SampleableType (challengeSpec plainRoles s q) :=
  nomatch q.val

private instance : DecidableEq (ChallengeNode plainRoles s) := fun q => nomatch q.val

private abbrev input : Relation Unit := .ofRel fun _ (_ : Unit) => False

private def game (b : Bool) :=
  (world.prod (.cached _)).experiment
    (srExtractionGame verifier decode (fun _ _ _ _ => ()) failExtract (prover b))

private theorem game_eq (b : Bool) : game b = pure ⟨(), obs true b, none⟩ := rfl

/-- The bad event has probability one when the verifier accepts a valid payload and the
extractor returns no witness. -/
example : Pr{let z ← game true}[judgement.valid z.2.1 ∧
    ∀ w ∈ z.2.2, ¬input.rel z.1 w] = 1 := by
  classical
  rw [game_eq, prEvent_pure]
  exact ite_eq_left ⟨⟨true, rfl, true, rfl, rfl⟩, fun _ h => nomatch h⟩

/-- The false payload decodes to a witness that fails the relation at the accepted statement. -/
example : ¬ judgement.valid (obs true false) := by
  rintro ⟨t, h, w, hd, hw⟩
  change some true = some t at h
  obtain rfl := Option.some.inj h
  change some false = some w at hd
  obtain rfl := Option.some.inj hd
  contradiction

namespace Branch

private abbrev protocol : Protocol := .message Bool fun _ => .done

/-- The statement of a branch: `Unit` after `true`, `Empty` after `false`. -/
private abbrev BranchTarget : Bool → Type
  | true => Unit
  | false => Empty

/-- The output statement: a Boolean tagging a statement of its branch. -/
private abbrev Target := (b : Bool) × BranchTarget b

private def branchVerifier : Verifier emptySpec protocol Unit Target where
  decide _ path _ := match path with
    | ⟨true, _⟩ => pure ⟨true, ()⟩
    | ⟨false, _⟩ => failure

private abbrev Payload (_ : Unit) (_ : Path protocol) := Unit

private def choose (b : Bool) : SRProver emptySpec Unit protocol Payload :=
  pure ⟨(), ⟨b, ()⟩, ()⟩

private instance : IsEmpty (ChallengeNode plainRoles protocol) := by
  constructor
  rintro ⟨node, h⟩
  rcases node with ⟨⟩ | ⟨_, rest⟩
  · contradiction
  · nomatch rest

private instance : DecidableEq (ChallengeNode plainRoles protocol) := fun q => isEmptyElim q

private instance (q : ChallengeNode plainRoles protocol) :
    SampleableType (challengeSpec plainRoles protocol q) := isEmptyElim q

private abbrev counts (_ : (unifSpec + (emptySpec + keyedChallengeSpec Unit protocol)).Domain) :=
  True

private abbrev Record := SROutcome emptySpec Unit protocol Payload Target

private instance : MeasurableSpace Record := ⊤

/-- The prover for branch `b` submits a unit payload and makes zero oracle queries. -/
private def bounded (b : Bool) :
    (branchVerifier.srModel (Out := Payload) world counts 0).Adv :=
  ⟨choose b, isQueryBoundP_pure ..⟩

private def branchOutput : Relation Target :=
  .ofRel fun _ (_ : Unit) => True

private def claim (obs : Record) : Option Target :=
  match obs.path with
  | ⟨true, _⟩ => some ⟨true, ()⟩
  | ⟨false, _⟩ => none

private def branchDecode (_ : Unit) (path : Path protocol) (_ : PlainView protocol path)
    (_ : Target)
    (w : Payload () path) : Option Unit := some w

private def branchJudgement := SROutcome.outputJudgement branchOutput claim branchDecode

private def observed (obs : Record) :=
  (obs.verdict.isSome, (branchJudgement.proverStatement obs).isSome)

example : observed <$>
    srGame branchVerifier (bounded true).val = pure (true, true) := rfl

example : observed <$>
    srGame branchVerifier (bounded false).val = pure (false, false) := rfl

/-- The accepted statement on the `true` branch carries the tag `true` of its path. -/
example : (fun obs : Record => (obs.path.1, obs.verdict.map Sigma.fst)) <$>
    srGame branchVerifier (bounded true).val = pure (true, some true) := rfl

example (E : SRExtractor emptySpec Unit protocol input.Witness Payload)
    (h : branchVerifier.srKnowledgeSoundnessWith world counts input branchOutput claim
      branchDecode (fun _ _ _ w => w) E 0 0) :
    branchVerifier.srKnowledgeSoundness world counts input branchOutput claim branchDecode
      (fun _ _ _ w => w) 0 0 :=
  ⟨E, h⟩

end Branch

namespace Coin

private abbrev protocol : Protocol := .challenge Bool .done

private instance : DecidableEq (ChallengeNode plainRoles protocol) := by
  rintro ⟨(_ | ⟨_, tail⟩), _⟩ ⟨(_ | ⟨_, other⟩), _⟩
  · exact isTrue rfl
  · exact other.elim
  · exact tail.elim
  · exact tail.elim

private instance (q : ChallengeNode plainRoles protocol) :
    SampleableType (challengeSpec plainRoles protocol q) :=
  match q with
  | ⟨.inl _, _⟩ => inferInstanceAs (SampleableType Bool)
  | ⟨.inr ⟨_, tail⟩, _⟩ => tail.elim

private abbrev counts (_ : (unifSpec + (emptySpec + keyedChallengeSpec Unit protocol)).Domain) :=
  True

private abbrev Payload (_ : Unit) (_ : Path protocol) := Bool

private abbrev Record := SROutcome emptySpec Unit protocol Payload Unit

private def accept : Verifier emptySpec protocol Unit Unit where
  decide _ _ _ := pure ()

private def output : Relation Unit :=
  .ofRel fun _ (b : Bool) => b = true

private def decode (_ : Unit) (path : Path protocol) (view : PlainView protocol path) (_ : Unit)
    (payload : Bool) : Option Bool :=
  some (Bool.xor payload view.val.1)

private def judgement := SROutcome.outputJudgement output (SROutcome.verdict : Record → _) decode

private def obs (payload challenge : Bool) : Record :=
  ⟨(), ⟨(), ()⟩, toPlainView protocol ⟨challenge, ()⟩, payload, some (), [], []⟩

/-- For either payload, exactly one completed challenge decodes to a valid witness. -/
private theorem valid_iff (payload challenge : Bool) :
    judgement.valid (obs payload challenge) ↔ challenge = !payload := by
  cases payload <;> cases challenge <;>
    simp [judgement, OutputJudgement.valid, SROutcome.outputJudgement, obs, decode, output] <;> rfl

private def prover (payload : Bool) : SRProver emptySpec Unit protocol Payload :=
  pure ⟨(), ⟨(), ()⟩, payload⟩

private def failExtract :
    SRExtractor emptySpec Unit protocol input.Witness (fun _ _ => Unit) :=
  .ofDeterministic fun _ _ _ => none

private abbrev Result := Σ stmt : Unit, Record × Option (input.Witness stmt)

private def game (adv : SRProver emptySpec Unit protocol Payload) : ProbComp Result :=
  (world.prod (.cached _)).experiment
    (srExtractionGame accept (outputRelation := output) decode (fun _ _ _ _ => ()) failExtract adv)

private def bad (z : Result) : Prop :=
  judgement.valid z.2.1 ∧ ∀ w ∈ z.2.2, ¬input.rel z.1 w

private theorem game_eq (payload : Bool) :
    game (prover payload) = (fun b => ⟨(), obs payload b, none⟩) <$> ($ᵗ Bool : ProbComp Bool) := by
  apply congrArg (OracleComp.queryBind (spec := unifSpec) (α := Result) 1)
  funext answer
  change Fin 2 at answer
  fin_cases answer <;> rfl

private def returnBit : SRExtractor emptySpec Unit protocol (fun _ => Bool) Payload where
  extract _ _ _ bit _ _ := OptionT.mk (pure (some bit))

/-- With payload `false`, extraction returns the challenge from the same completion. -/
example :
    (world.prod (.cached _)).experiment
        (srExtractionGame accept (outputRelation := output) decode (fun _ _ _ bit => bit) returnBit
          (prover false)) =
      (fun b => ⟨(), obs false b, some b⟩) <$> ($ᵗ Bool : ProbComp Bool) := by
  apply congrArg (OracleComp.queryBind (spec := unifSpec) (α := Σ _ : Unit, Record × Option Bool) 1)
  funext answer
  change Fin 2 at answer
  fin_cases answer <;> rfl

/-- For either payload, the verifier accepts with a valid decoded witness and extraction fails
with probability one half. -/
private theorem bad_probability (payload : Bool) :
    Pr{let z ← game (prover payload)}[bad z] = 1 / 2 := by
  rw [game_eq, prEvent_map]
  rw [prEvent_congr _ _ (fun b => b = !payload) (fun b => by
    simpa [bad] using valid_iff payload b)]
  rw [SampleableType.prEvent_uniformSample_eq_singleton, one_div]
  simp

/-- At budget zero, one half is the sharp SR knowledge error for the failing extractor. -/
example (ε : ℝ≥0∞) :
    accept.srKnowledgeSoundnessWith world counts input output (SROutcome.verdict : Record → _)
      decode (fun _ _ _ _ => ()) failExtract 0 ε ↔ 1 / 2 ≤ ε := by
  let : MeasurableSpace Unit := ⊤
  let : MeasurableSpace Record := ⊤
  let : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  have hbad : MeasurableSet {z | bad z} := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro stmt
    change MeasurableSet {z : Record × Option (input.Witness stmt) |
      judgement.valid z.1 ∧ ∀ w ∈ z.2, ¬input.rel stmt w}
    simp only [Option.mem_def, not_false_eq_true, implies_true, and_true,
      measurableSet_setOfPred]
    exact (Measurable.of_discrete : Measurable judgement.valid).comp measurable_fst
  have hmeasure (adv : SRProver emptySpec Unit protocol Payload) :
      𝒟[game adv] {z | bad z} = Pr{let z ← game adv}[bad z] :=
    (prEvent_eq_evalDist _ _ (measurableSet_setOfPred.mp hbad)).symm
  constructor
  · intro h
    have hb := (h ⟨prover false, isQueryBoundP_pure ..⟩).2.2
    change 𝒟[game (prover false)] {z | bad z} ≤ ε at hb
    rwa [hmeasure, bad_probability] at hb
  · intro hε adv
    refine ⟨accept.srExtractionInterface_marginal world counts 0 (outputRelation := output) decode
      (fun _ _ _ _ => ()) failExtract adv, le_rfl, ?_⟩
    change 𝒟[game adv.val] {z | bad z} ≤ ε
    rw [hmeasure]
    obtain ⟨adv, hbound⟩ := adv
    induction adv using OracleComp.inductionOn with
    | pure result =>
      obtain ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩, payload⟩ := result
      exact (bad_probability payload).le.trans hε
    | query_bind q next _ =>
      have hq := ((isQueryBoundP_query_bind_iff counts q next 0).mp hbound).1
      exact hq.elim (fun h => (h trivial).elim) (fun h => (Nat.lt_irrefl 0 h).elim)

private def challenge (tr : Transcript protocol) : Bool := tr.1

private def acceptTrue : Verifier emptySpec protocol Unit Unit where
  decide _ _ view := OptionT.mk (pure (if challenge view.val = true then some () else none))

private abbrev Witness (_ : Unit) (tr : Transcript protocol) :=
  { _u : Unit // challenge tr = true }

private def decodeRBR (stmt : Unit) (tr : Transcript protocol) (_ : Unit) :
    Option (Witness stmt tr) :=
  if h : challenge tr = true then some ⟨(), h⟩ else none

private abbrev unitRelation : Relation Unit := .ofRel fun _ (_ : Unit) => True

private def relOut (stmt : Unit) (tr : Transcript protocol) (_ : Unit)
    (_ : Witness stmt tr) : Prop := True

private theorem rbr :
    acceptTrue.rbrKnowledgeSoundnessOfNodes world.impl unitRelation.rel
      relOut (challengeQueryImpl plainRoles protocol) (fun _ => 0) := by
  refine ⟨{
    Witness := fun _ {_} _ _ => Unit
    toFun := fun _ {_} _ _ _ => True
    extractRoot := fun _ _ => some ()
    extractStep := fun _ {_ _} _ _ _ _ => ()
    extractLeaf := fun _ _ _ _ => ()
    emptyTranscript := fun _ _ _ => ⟨(), rfl, trivial⟩
    proverMove := fun {_ _} _ _ _ _ _ _ _ => trivial
    fullTranscript := fun _ _ _ _ _ => trivial }, ?_⟩
  intros
  simp

/-- On the rejecting view, the completed-view extractor returns no witness. -/
example :
    ((rbr.choose.srExtractor (ambient := emptySpec) (WitOut := fun _ _ => Unit) decodeRBR).extract
      () _ (toPlainView protocol ⟨false, ()⟩) () [] []).run = pure none := rfl

/-- The verifier that accepts only challenge `true` has zero SR knowledge error at every budget
with a decoder that succeeds at challenge `true`. -/
example (Q : ℕ) :
    acceptTrue.srKnowledgeSoundness (Out := fun _ _ => Unit) world counts unitRelation
      unitRelation SROutcome.verdict (fun _ _ _ _ w => some w)
      (fun _ _ _ w => w) Q 0 := by
  simpa using Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness
    (world := world) (counts := counts) (inputRelation := unitRelation)
    (outputRelation := unitRelation) (Out := fun _ _ => Unit)
    (WitOut := fun _ _ => Unit) (Q := Q) (statement := SROutcome.verdict)
    (witness := fun _ _ _ _ w => some w) (readWitness := fun _ _ _ w => w) rbr decodeRBR
    (by
      intro stmt tr t w h _
      obtain ⟨st, verdict, final, hrun, rfl⟩ :=
        (acceptTrue.validAcceptance_iff_support world.impl stmt tr _).mp h
      change (some verdict, final) ∈ support
        (pure ((if challenge tr = true then some () else none), st) : ProbComp _) at hrun
      rw [support_pure, Set.mem_singleton_iff] at hrun
      cases hb : challenge tr with
      | false => simp [hb] at hrun
      | true => exact ⟨⟨(), hb⟩, by simp [decodeRBR, hb], trivial⟩)
    (fun _ => trivial)

end Coin

end Interactive.Tests.SRWitness
