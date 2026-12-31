/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Security.Composition.RoundByRoundKnowledge
import ArkLibTest.Interactive.Support

/-!
# Knowledge composition across an oracle seam

The prefix prover sends a natural-number oracle, receives a Boolean challenge and sends a public
Boolean selector. The selector chooses a public unit-message suffix or an oracle-message suffix.
The challenge changes the returned claim and private output independently of that choice. Witness
carriers depend on the prefix oracle message. The tests extract on both challenges and both suffix
protocol specs, identify leaf relations and close the exported oracle with data from the same
execution.
-/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp MeasureTheory
open scoped ENNReal

-- Disposition IDs refer to docs/design/interaction-layer/knowledge-composition-disposition.md.

namespace Interactive.KnowledgeCompositionTests

/-- The carriers of no input oracles. -/
abbrev NoData : PEmpty.{1} → Type := fun i => i.elim

/-- No input oracles. -/
@[instance_reducible] def noInputs : OracleBundle :=
  OracleBundle.ofIndexed NoData fun i => i.elim

/-- The input data of `noInputs`. -/
def noData : ∀ i, NoData i := fun i => i.elim

/-- One exported scalar oracle. -/
@[instance_reducible] def exportFamily : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : PUnit => Nat) fun _ => OracleInterface.instDefault

/-- The prefix sends an oracle, draws a challenge and sends a public protocol-spec selector. -/
@[instance_reducible] def firstProtocolSpec : OracleProtocolSpec :=
  .liftBind (.oracle Nat OracleInterface.instDefault) fun _ =>
    .liftBind (.challenge Bool) fun _ =>
      .liftBind (.message Bool) fun _ => .pure ⟨⟩

/-- A public selector chooses a public unit message or a natural-number oracle message. -/
@[instance_reducible] def secondProtocolSpec (choice : Bool) : OracleProtocolSpec :=
  if choice then .liftBind (.message Unit) fun _ => .pure ⟨⟩
  else .liftBind (.oracle Nat OracleInterface.instDefault) fun _ => .pure ⟨⟩

/-- The number sent in a natural-number oracle message. -/
abbrev payload : Move oracleRoles (.oracle Nat OracleInterface.instDefault) → Nat := id

/-- A Boolean challenge. -/
abbrev bit : Move oracleRoles (.challenge Bool) → Bool := id

/-- The suffix protocol spec depends only on the public prover selector. -/
abbrev suffix : Path firstProtocolSpec → OracleProtocolSpec := fun path =>
    secondProtocolSpec path.2.2.1

/-- The prefix protocol followed by the selected suffix. -/
abbrev combined : OracleProtocolSpec := firstProtocolSpec.append suffix

/-- The prefix verifier returns the challenge from its view and exports the sent oracle. -/
def firstVerifier : OracleVerifier firstProtocolSpec Unit Bool noInputs
    exportFamily where
  verify _ v := pure (show Bool from v.2.1)
  outputMap _ v :=
    { f := fun x _ => x.2.1
      impl := ⟨fun q => liftM ((pathBundle noInputs firstProtocolSpec v.path).spec.query (.inr
        (.inl q.2)))⟩
      law := fun _ _ => rfl }

/-- The suffix verifier accepts its input statement and passes the export through. -/
def secondVerifier (path : Path firstProtocolSpec) : OracleVerifier (suffix path)
    Bool Bool exportFamily exportFamily where
  verify stmt _ := pure stmt
  outputMap _ _ := OracleMap.fst _ _

/-- The composite output map is the suffix output map after `suffixRoute`. -/
def compatible :
    OracleVerifier.OutputCompatibility firstVerifier secondVerifier where
  outputMap stmt v :=
    ((secondVerifier (Generic.Transcript.split firstProtocolSpec suffix v).1.path).outputMap false
      (Generic.Transcript.split firstProtocolSpec suffix v).2).comp
      (OracleVerifier.suffixRoute firstVerifier stmt v)
  agrees _ _ _ _ _ := rfl

/-- The appended verifier. -/
def composed := firstVerifier.append secondVerifier compatible

/-- A completed prefix transcript. -/
abbrev firstPath (n : Nat) (b : Bool) (choice : Bool) :
    OracleTranscript firstProtocolSpec := ⟨n, b, choice, ⟨⟩⟩

-- Disposition KC-093.
/-- The exported oracle of every completed prefix transcript is its sent oracle message. -/
example (n : Nat) (b : Bool) (choice : Bool) :
    (firstVerifier.outputMap ()
      (toView firstProtocolSpec (firstPath n b choice))).f
        (noData, viewMessages firstProtocolSpec (firstPath n b choice)) ⟨⟩ = n := rfl

/-- A completed suffix transcript at either public selector value. -/
def secondPath (choice : Bool) (m : Nat) : OracleTranscript (secondProtocolSpec choice) := by
  cases choice
  · exact ⟨m, ⟨⟩⟩
  · exact ⟨(), ⟨⟩⟩

/-- The composite exports the prefix oracle message on either selected suffix protocol spec and
either challenge. -/
theorem composed_export_eq (n : Nat) (b choice : Bool) (m : Nat) :
    let tr := Generic.Transcript.append firstProtocolSpec suffix
      (firstPath n b choice) (secondPath choice m)
    (composed.outputMap () (toView combined tr)).f
      (noData, viewMessages combined tr) ⟨⟩ = n := by
  dsimp only
  cases choice <;> kernel_rfl

/-! ### Runs -/

/-- The prefix prover sends `7` and keeps it as private memory. -/
def firstProver (choice : Bool) : OracleProverStrategy
    OracleSpec.emptySpec firstProtocolSpec (fun _ => Nat) :=
  pure ⟨(7 : Nat), pure fun _ => pure ⟨choice, pure (7 : Nat)⟩⟩

/-- The suffix prover sends `5` after a true challenge and `99` after a false one, with private
output `41` or `73`. -/
def secondProver (tr : OracleTranscript firstProtocolSpec) (_ : Nat) :
    OracleComp OracleSpec.emptySpec
      (OracleProverStrategy OracleSpec.emptySpec
        (suffix tr.path) (fun _ => Nat)) := by
  rcases tr with ⟨n, b, choice, ⟨⟩⟩
  cases choice
  · exact pure (pure ⟨(cond b 5 99 : Nat), pure (cond b 41 73 : Nat)⟩)
  · exact pure (pure ⟨(), pure (cond b 41 73 : Nat)⟩)

/-- The whole prover. -/
def prover (choice : Bool) : OracleProverStrategy OracleSpec.emptySpec combined (fun _ => Nat) :=
  Generic.ProverStrategy.append (firstProver choice) secondProver

/-- Answers the only challenge of the composite with `b`. -/
def handler (b : Bool) :
    QueryImpl (OracleSpec.emptySpec + challengeSpec oracleRoles combined) Id where
  toFun
  | .inl i => i.elim
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inl _⟩, _⟩ => (pure b : Id Bool)
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inr ⟨choice, node⟩⟩⟩, h⟩ => by
      cases choice <;> rcases node with (_ | ⟨_, node⟩)
      all_goals first | cases h | cases node

/-- The sent oracle message, the challenge, the private output, and the claim with its exported
oracle, of the composite run with challenge `b`. -/
def observed (choice b : Bool) : Nat × Bool × Nat × Option (Bool × Nat) :=
  let result := simulateQ (handler b) (composed.run () noData (prover choice))
  (payload result.1.1, bit result.1.2.1, result.2.1,
    result.2.2.map (fun z => (z.1, z.2 ⟨⟩)))

-- Disposition KC-207.
/-- The composite run returns the prefix oracle message, the challenge, the suffix private output
and the claim, with the exported oracle read from the prefix oracle message. -/
theorem observed_eq (choice b : Bool) :
    observed choice b = (7, b, if b then 41 else 73, some (b, 7)) := by
  cases choice <;> cases b <;> kernel_rfl

-- Disposition KC-215.
/-- info: (7, true, 41, some (true, 7)) -/
#guard_msgs in
#eval observed true true

/-- info: [true, true, true, true] -/
#guard_msgs in
#eval [observed false false == (7, false, 73, some (false, 7)),
  observed false true == (7, true, 41, some (true, 7)),
  observed true false == (7, false, 73, some (false, 7)),
  observed true true == (7, true, 41, some (true, 7))]

/-! ### Challenge sampling

The composite challenge is drawn by the prefix draw, and the suffix draw is consulted only on the
suffix, which has no challenge.
-/

/-- The prefix draws `true`. -/
def firstDraw : QueryImpl (challengeSpec oracleRoles firstProtocolSpec) ProbComp where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => (pure true : ProbComp Bool)
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- The suffix has no challenge. -/
def secondDraw (path : Path firstProtocolSpec) :
    QueryImpl (challengeSpec oracleRoles (suffix path)) ProbComp := by
  rcases path with ⟨_, _, choice, ⟨⟩⟩
  cases choice
  all_goals
    exact ⟨fun c => match c with
      | ⟨.inl _, h⟩ => nomatch h
      | ⟨.inr ⟨_, n⟩, _⟩ => n.elim⟩

/-- The prefix prover over `ProbComp`. -/
def firstProbProver (choice : Bool) : Focal oracleRoles ProbComp firstProtocolSpec (fun _ => Nat) :=
  pure ⟨(7 : Nat), pure fun _ => pure ⟨choice, pure (7 : Nat)⟩⟩

/-- The suffix prover over `ProbComp`. -/
def secondProbProver (choice : Bool) :
    Focal oracleRoles ProbComp (secondProtocolSpec choice) (fun _ => Nat) := by
  cases choice
  · exact pure ⟨(5 : Nat), pure (41 : Nat)⟩
  · exact pure ⟨(), pure (41 : Nat)⟩

/-- The actual suffix message, with its public or oracle constructor. -/
def secondMessage (choice : Bool) (tr : OracleTranscript (secondProtocolSpec choice)) :
    Unit ⊕ Nat := by
  cases choice
  · exact .inr (payload tr.1)
  · exact .inl tr.1

-- Disposition KC-219.
/-- The prefix run under `sampler oracleRoles firstProtocolSpec firstDraw` has challenge `true`. -/
example (choice : Bool) : (fun z => (payload z.1.1, bit z.1.2.1, z.2.1)) <$>
    Interaction.TwoParty.Lens.run firstProtocolSpec (firstProbProver choice)
      (sampler oracleRoles firstProtocolSpec firstDraw) =
      (pure (7, true, 7) : ProbComp (Nat × Bool × Nat)) := rfl

-- Disposition KC-234.
/-- The suffix run under `sampler oracleRoles _ (secondDraw path)` returns the suffix message. -/
example (path : Path firstProtocolSpec) : (fun z => (secondMessage path.2.2.1 z.1, z.2.1)) <$>
    Interaction.TwoParty.Lens.run (suffix path) (secondProbProver path.2.2.1)
      (sampler oracleRoles (suffix path) (secondDraw path)) =
      (pure (if (show Bool from path.2.2.1) then Sum.inl () else Sum.inr 5, 41) :
        ProbComp ((Unit ⊕ Nat) × Nat)) := by
  rcases path with ⟨_, _, choice, ⟨⟩⟩
  cases choice <;> rfl

-- Disposition KC-249.
/-- Appending the samplers samples the composite with the combined draw. -/
theorem appendSampler_eq_combineDraw :
    appendSampler firstProtocolSpec suffix firstDraw (fun path => secondDraw path) =
      sampler oracleRoles combined (combineDraw oracleRoles firstProtocolSpec suffix firstDraw
        fun path => secondDraw path) :=
  appendOracleSampler_eq firstProtocolSpec suffix firstDraw fun path => secondDraw path

/-! ### State functions -/

/-- The input statement: a unit statement and no input data. -/
abbrev Stmt := Unit × (∀ i, NoData i)

/-- The empty oracle spec has no queries, so this implementation has nothing to answer. -/
def impl : QueryImpl OracleSpec.emptySpec (StateT Unit ProbComp) where
  toFun i := i.elim

/-- The prefix accepts with a true claim exactly when the challenge is true. -/
theorem firstVerifier_validAcceptance_iff (stmt : Stmt)
    (tr : OracleTranscript firstProtocolSpec) :
    firstVerifier.validAcceptance stmt tr {(claim, _) | claim = true} ↔ bit tr.2.1 = true := by
  rw [OracleVerifier.validAcceptance_iff_verifyWith]
  rcases tr with ⟨n, b, choice, ⟨⟩⟩
  have hv : firstVerifier.verifyWith stmt.1 (toView firstProtocolSpec ⟨n, b, choice, ⟨⟩⟩)
      (stmt.2, viewMessages firstProtocolSpec ⟨n, b, choice, ⟨⟩⟩) = some b := rfl
  rw [hv]
  cases b <;> simp [bit]

/-- The composite accepts with a true claim exactly when the challenge is true. -/
theorem composed_validAcceptance_iff (stmt : Stmt) (tr : OracleTranscript combined) :
    composed.validAcceptance stmt tr {(claim, _) | claim = true} ↔ bit tr.2.1 = true := by
  rw [OracleVerifier.validAcceptance_iff_verifyWith]
  rcases tr with ⟨n, b, choice, tr⟩
  cases choice <;> rcases tr with ⟨m, ⟨⟩⟩
  · have hv : composed.verifyWith stmt.1 (toView combined ⟨n, b, false, m, ⟨⟩⟩)
        (stmt.2, viewMessages combined ⟨n, b, false, m, ⟨⟩⟩) = some b := rfl
    rw [hv]
    cases b <;> simp [bit]
  · have hv : composed.verifyWith stmt.1 (toView combined ⟨n, b, true, m, ⟨⟩⟩)
        (stmt.2, viewMessages combined ⟨n, b, true, m, ⟨⟩⟩) = some b := rfl
    rw [hv]
    cases b <;> simp [bit]

/-- The prefix output witnesses: numbers below the sent oracle message plus one. -/
abbrev MidWitness (tr : OracleTranscript firstProtocolSpec) : Type := Fin (payload tr.1 + 1)

/-- The composite output witnesses: numbers below the prefix oracle message plus one, with a
unit. -/
abbrev OutWitness (tr : OracleTranscript combined) : Type := Fin (payload tr.1 + 1) × Unit

/-- The prefix valid output: acceptance with a true claim. -/
abbrev validMid (stmt : Stmt) (tr : OracleTranscript firstProtocolSpec) (_ : MidWitness tr) :
    Prop :=
  firstVerifier.validAcceptance stmt tr {(claim, _) | claim = true}

/-- The composite valid output: acceptance with a true claim. -/
abbrev validOutput (stmt : Stmt) (tr : OracleTranscript combined)
    (_ : OutWitness tr) : Prop :=
  composed.validAcceptance stmt tr {(claim, _) | claim = true}

/-- The suffix input relation: the prefix challenge was true. -/
abbrev relMid (tr₁ : OracleTranscript firstProtocolSpec) (_ : Stmt) (_ : MidWitness tr₁) : Prop :=
  bit tr₁.2.1 = true

/-- The prefix state function. After the oracle message `n`, witnesses lie in `Fin (n + 1)`, the
carrier of its output witnesses, and the leaf map is the identity; the state is false until the
challenge, and then holds exactly when the challenge is true. -/
def firstState : KnowledgeStateFunction oracleRoles firstProtocolSpec Stmt (fun _ => MidWitness)
    (fun _ =>
    Nat) (fun _ _ => False) validMid where
  Witness _ {_} pathPrefix history := match pathPrefix, history with
    | .root _, _ => Nat
    | .down _ _, history => Fin (payload history.1.val + 1)
  toFun _ {_} pathPrefix history _ := match pathPrefix, history with
    | .root _, _ => False
    | .down _ (.root _), _ => False
    | .down _ (.down _ _), history => bit history.2.1.val = true
  extractRoot _ w := some w
  extractStep _ {_ _} pathPrefix _ _ w := by
    cases pathPrefix with
    | root => exact w.val
    | down _ tail =>
      cases tail with
      | root => exact w
      | down _ tail =>
        cases tail with
        | root => exact w
        | down _ tail => cases tail
  extractLeaf _ pathPrefix history w := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down _ tail =>
        cases tail with
        | down _ tail =>
          cases tail
          exact w
  emptyTranscript _ _ h := ⟨_, rfl, h⟩
  proverMove pathPrefix _ _ ho _ _ h := by
    cases pathPrefix with
    | root => exact h
    | down _ tail =>
      cases tail with
      | root => exact nomatch ho
      | down _ tail =>
        cases tail with
        | root => exact h
        | down _ tail => cases tail
  fullTranscript pathPrefix history stmt _ h := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down _ tail =>
        cases tail with
        | down _ tail =>
          cases tail
          rcases history with ⟨⟨n, rfl⟩, ⟨⟨b, rfl⟩, ⟨⟨choice, rfl⟩, ⟨⟩⟩⟩⟩
          exact (firstVerifier_validAcceptance_iff stmt ⟨n, b, choice, ⟨⟩⟩).1 h

/-- The suffix state function after the prefix transcript `tr₁`. Its witnesses lie in
`Fin (n + 1)` for the prefix oracle message `n`, paired with a unit after the suffix message;
these are the carriers of its input and output witnesses, and its root and leaf maps are
identities. Its state holds exactly when the prefix challenge was true. -/
def secondState (tr₁ : OracleTranscript firstProtocolSpec) :
    KnowledgeStateFunction oracleRoles (suffix tr₁.path) Stmt
      (fun _ tr₂ => OutWitness (Generic.Transcript.append firstProtocolSpec suffix tr₁ tr₂))
      (fun _ => MidWitness tr₁) (relMid tr₁)
      (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append firstProtocolSpec suffix tr₁ tr₂)
        w) := by
  rcases tr₁ with ⟨n, b, choice, ⟨⟩⟩
  cases choice
  · exact {
      Witness _ {_} pathPrefix _ := match pathPrefix with
        | .root _ => Fin (payload n + 1)
        | .down _ _ => Fin (payload n + 1) × Unit
      toFun _ {_} _ _ _ := b = true
      extractRoot _ w := some w
      extractStep _ {_ _} pathPrefix _ _ w := by
        cases pathPrefix with
        | root => exact w.1
        | down _ tail => cases tail
      extractLeaf _ pathPrefix _ w := by
        cases pathPrefix with
        | down _ tail =>
          cases tail
          exact w
      emptyTranscript _ _ h := ⟨_, rfl, h⟩
      proverMove _ _ _ _ _ _ h := h
      fullTranscript pathPrefix history stmt _ h := by
        cases pathPrefix with
        | down _ tail =>
          cases tail
          rcases history with ⟨⟨m, rfl⟩, ⟨⟩⟩
          exact (composed_validAcceptance_iff stmt
            (Generic.Transcript.append firstProtocolSpec suffix ⟨n, b, false, ⟨⟩⟩ ⟨m, ⟨⟩⟩)).1 h
    }
  · exact {
      Witness _ {_} pathPrefix _ := match pathPrefix with
        | .root _ => Fin (payload n + 1)
        | .down _ _ => Fin (payload n + 1) × Unit
      toFun _ {_} _ _ _ := b = true
      extractRoot _ w := some w
      extractStep _ {_ _} pathPrefix _ _ w := by
        cases pathPrefix with
        | root => exact w.1
        | down _ tail => cases tail
      extractLeaf _ pathPrefix _ w := by
        cases pathPrefix with
        | down _ tail =>
          cases tail
          exact w
      emptyTranscript _ _ h := ⟨_, rfl, h⟩
      proverMove _ _ _ _ _ _ h := h
      fullTranscript pathPrefix history stmt _ h := by
        cases pathPrefix with
        | down _ tail =>
          cases tail
          rcases history with ⟨⟨m, rfl⟩, ⟨⟩⟩
          exact (composed_validAcceptance_iff stmt
            (Generic.Transcript.append firstProtocolSpec suffix ⟨n, b, true, ⟨⟩⟩ ⟨m, ⟨⟩⟩)).1 h
    }

/-- A suffix root state extracts a witness that the prefix accepts as a valid output. -/
theorem suffixRoot_extract_validMid (tr₁ : OracleTranscript firstProtocolSpec) (stmt : Stmt)
    (w : (secondState tr₁).Witness stmt (.root _) ⟨⟩) (h : (secondState tr₁).toFun stmt (.root _) ⟨⟩
      w) :
    ∃ wit, (secondState tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit := by
  rcases tr₁ with ⟨n, b, choice, ⟨⟩⟩
  cases choice <;> exact ⟨w, rfl, (firstVerifier_validAcceptance_iff stmt _).2 h⟩

/-- The composite state function. -/
def compositeState :=
  KnowledgeStateFunction.append firstState secondState suffixRoot_extract_validMid

/-- The input statement. -/
def stmt₀ : Stmt := ((), noData)

/-- Failed extraction keeps the supplied output witness when identifying a receiver step. -/
example (n : Nat) (choice : Bool) (w : Fin (n + 1)) :
    firstState.BadChallengeAlong stmt₀ (firstPath n true choice) w :=
  firstState.extraction_failure_implies_badChallengeAlong stmt₀ (firstPath n true choice) w
    ((firstVerifier_validAcceptance_iff stmt₀ _).2 rfl) (fun _ _ => id)

/-- The composite transcript with challenge `true`. -/
def truePath : OracleTranscript combined :=
  Generic.Transcript.append firstProtocolSpec suffix (firstPath 7 true true) (secondPath true 5)

/-- The composite transcript with challenge `false`. -/
def falsePath : OracleTranscript combined :=
  Generic.Transcript.append firstProtocolSpec suffix (firstPath 7 false false) (secondPath false 99)

-- Disposition KC-095.
/-- Prefix extraction on the oracle message `7` takes its output witness in `Fin 8`. -/
example :
    firstState.extractAlong stmt₀ (firstPath 7 true true) (⟨6, by decide⟩ : Fin 8) = some 6 :=
  rfl

/-- info: some 6 -/
#guard_msgs in
#eval firstState.extractAlong stmt₀ (firstPath 7 true true) (⟨6, by decide⟩ : Fin 8)

/-- The output witnesses of the composite at every transcript are the carrier `Fin (n + 1) × Unit`
of the prefix oracle message `n`. -/
example (n : Nat) (b : Bool) (choice : Bool) (m : Nat) :
    OutWitness (Generic.Transcript.append firstProtocolSpec suffix (firstPath n b choice)
      (secondPath choice m)) =
      (Fin (n + 1) × Unit) := by cases choice <;> rfl

-- Disposition KC-268, KC-271.
/-- Composite extraction succeeds with the value of the output witness after running suffix
extraction and then prefix extraction. -/
theorem compositeState_extractAlong (n : Nat) (b : Bool) (choice : Bool) (m : Nat)
    (w : Fin (n + 1) × Unit) :
    compositeState.extractAlong stmt₀
      (Generic.Transcript.append firstProtocolSpec suffix (firstPath n b choice)
        (secondPath choice m)) w = some w.1.val := by
  cases choice <;> exact
    (KnowledgeStateFunction.extractAlong_append firstState secondState
      suffixRoot_extract_validMid stmt₀ (firstPath n b _) (secondPath _ m) w).trans rfl

-- Disposition KC-268.
example :
    compositeState.extractAlong stmt₀ truePath (⟨⟨6, by decide⟩, ()⟩ : Fin 8 × Unit) = some 6 :=
  compositeState_extractAlong 7 true true 5 _

-- Disposition KC-271.
example :
    compositeState.extractAlong stmt₀ falsePath (⟨⟨6, by decide⟩, ()⟩ : Fin 8 × Unit) = some 6 :=
  compositeState_extractAlong 7 false false 99 _

-- Disposition KC-274.
/-- info: some 6 -/
#guard_msgs in
#eval compositeState.extractAlong stmt₀ truePath (⟨⟨6, by decide⟩, ()⟩ : Fin 8 × Unit)

-- Disposition KC-276.
/-- info: some 6 -/
#guard_msgs in
#eval compositeState.extractAlong stmt₀ falsePath (⟨⟨6, by decide⟩, ()⟩ : Fin 8 × Unit)

-- Disposition KC-308.
/-- On the true path, the composite leaf witness of an output witness in `Fin 8 × Unit` keeps
its value. -/
example : (compositeState.leafWitness stmt₀ truePath
    (⟨⟨6, by decide⟩, ()⟩ : Fin 8 × Unit)).1.val = 6 := rfl

/-- At every composite transcript, the leaf witness carrier is the output witness carrier and
the leaf witness is the output witness. -/
theorem composite_leafWitness (n : Nat) (b : Bool) (choice : Bool) (m : Nat)
    (w : Fin (n + 1) × Unit) :
    HEq (compositeState.leafWitness stmt₀
      (Generic.Transcript.append firstProtocolSpec suffix
        (firstPath n b choice) (secondPath choice m)) w) w := by
  cases choice <;> rfl

/-- The oracle suffix's leaf witness equals the supplied witness, on either challenge. -/
example (n : Nat) (b : Bool) (m : Nat) (w : Fin (n + 1) × Unit) :
    compositeState.leafWitness stmt₀
      (Generic.Transcript.append firstProtocolSpec suffix
        (firstPath n b false) (secondPath false m)) w = w := rfl

/-- The public suffix's leaf witness equals the supplied witness, on either challenge. -/
example (n : Nat) (b : Bool) (w : Fin (n + 1) × Unit) :
    compositeState.leafWitness stmt₀
      (Generic.Transcript.append firstProtocolSpec suffix
        (firstPath n b true) (secondPath true 0)) w = w := rfl

/-- The composite state at the leaf holds exactly when the composite accepts. -/
theorem composite_leaf_iff (n : Nat) (b : Bool) (choice : Bool) (m : Nat)
    (w : Fin (n + 1) × Unit) :
    compositeState.toFun stmt₀
        (completeSpine oracleRoles
          (Generic.Transcript.append firstProtocolSpec suffix (firstPath n b choice)
            (secondPath choice m)))
        (completeMoves oracleRoles _)
        (compositeState.leafWitness stmt₀
          (Generic.Transcript.append firstProtocolSpec suffix (firstPath n b choice)
            (secondPath choice m)) w) ↔
      validOutput stmt₀
        (Generic.Transcript.append firstProtocolSpec suffix (firstPath n b choice)
          (secondPath choice m)) w := by
  cases choice <;> exact
    (KnowledgeStateFunction.toFun_leafWitness_append firstState secondState
      suffixRoot_extract_validMid stmt₀ (firstPath n b _) (secondPath _ m) w).trans
      (composed_validAcceptance_iff stmt₀
        (Generic.Transcript.append firstProtocolSpec suffix
          (firstPath n b _) (secondPath _ m))).symm

-- Direct-family corollaries: the witness is given in the family at the completed transcript.
/-- The prefix protocol after its oracle message. -/
abbrev afterFirst : OracleProtocolSpec := .liftBind (.challenge Bool) fun _ =>
  .liftBind (.message Bool) fun _ => .pure ⟨⟩

/-- Prefix extraction below the oracle message `n` is the extraction of the restricted state
function on the same output witness. -/
example (n : Move oracleRoles (.oracle Nat OracleInterface.instDefault))
    (tr : OracleTranscript afterFirst)
    (w : MidWitness ⟨n, PartialTranscriptAt.completeWith oracleRoles (.root afterFirst) ⟨⟩ tr⟩) :
    firstState.extractFrom stmt₀ (.down (oracleRoles.toFunB _ n) (.root afterFirst))
        ⟨⟨n, rfl⟩, ⟨⟩⟩ tr
        (cast (congrArg MidWitness
          (PartialTranscriptAt.completeWith_down oracleRoles (next := fun _ => afterFirst) n
            (.root afterFirst) ⟨⟩ tr).symm) w) =
      (firstState.child n).extractFrom stmt₀ (.root afterFirst) ⟨⟩ tr w :=
  KnowledgeStateFunction.extractFrom_child_family firstState stmt₀ n (.root afterFirst) ⟨⟩ tr w

/-- The direct-family corollary for composites applies to an output witness given in the family at
the completed transcript, without a transport argument. -/
example (n : Move oracleRoles (.oracle Nat OracleInterface.instDefault))
    (tr : OracleTranscript (afterFirst.append fun path => suffix ⟨oracleRoles.toFunB _ n,
      path⟩))
    (w : OutWitness ⟨n, PartialTranscriptAt.completeWith oracleRoles (.root _) ⟨⟩ tr⟩) : True := by
  have _ := KnowledgeStateFunction.extractFrom_append_down_family firstState secondState
    suffixRoot_extract_validMid stmt₀ n (.root _) ⟨⟩ tr w
  trivial

/-! ### Security -/

-- Disposition KC-068.
/-- The prefix verifier is round-by-round knowledge sound with error one. -/
theorem first_rbrKnowledgeSoundnessUsing :
    rbrKnowledgeSoundnessUsing oracleRoles firstProtocolSpec (StmtIn := Stmt)
      (fun _ (_ : Nat) => False) validMid firstDraw (fun _ => 1) :=
  ⟨firstState, fun _ _ _ _ _ _ => prEvent_le_one _⟩

-- Disposition KC-120, KC-131.
/-- Every suffix state function is locally bounded with error one. -/
theorem second_rbrKnowledgeSoundnessUsing (tr₁ : OracleTranscript firstProtocolSpec) :
    rbrKnowledgeSoundnessUsing oracleRoles (suffix
    (Generic.Transcript.path
    tr₁)) (relMid tr₁)
      (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append firstProtocolSpec suffix tr₁ tr₂)
        w)
      (secondDraw tr₁.path) (fun _ => 1) :=
  ⟨secondState tr₁, fun _ _ _ _ _ _ => prEvent_le_one _⟩

-- Disposition KC-135.
/-- The composite state function is locally bounded by the combined errors. -/
example : compositeState.LocallyBounded
    ⟨combineDraw oracleRoles firstProtocolSpec suffix firstDraw fun path => secondDraw path⟩
    (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles firstProtocolSpec suffix (fun _ => 1)
      (fun _ _ => 1)) :=
  KnowledgeStateFunction.LocallyBounded.append suffixRoot_extract_validMid
    (fun _ _ _ _ _ _ => prEvent_le_one _)
    (fun _ _ _ _ _ _ _ => prEvent_le_one _)

-- Disposition KC-135, KC-303.
/-- The appended verifier is round-by-round knowledge sound with the combined errors. -/
theorem composed_rbrKnowledgeSoundnessUsing :
    rbrKnowledgeSoundnessUsing oracleRoles combined (StmtIn := Stmt)
      (fun _ (_ : Nat) => False) validOutput
      ⟨combineDraw oracleRoles firstProtocolSpec suffix firstDraw fun path' => secondDraw path'⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles firstProtocolSpec suffix (fun _ => 1)
        (fun _ _ => 1)) :=
  rbrKnowledgeSoundnessUsing_append oracleRoles first_rbrKnowledgeSoundnessUsing
    second_rbrKnowledgeSoundnessUsing
    (fun tr₁ stmt _ h => (firstVerifier_validAcceptance_iff stmt tr₁).2 h)

/-- The suffix state function over the suffix statement, a Boolean claim, after the prefix
transcript `tr₁`; its witness carriers read the prefix oracle message. -/
def suffixState (tr₁ : OracleTranscript firstProtocolSpec) :
    KnowledgeStateFunction oracleRoles (suffix tr₁.path) Bool
      (fun _ tr₂ => OutWitness (Generic.Transcript.append firstProtocolSpec suffix tr₁ tr₂))
      (fun _ => MidWitness tr₁) (fun t _ => t = true) (fun t _ _ => t = true) := by
  rcases tr₁ with ⟨n, b, choice, ⟨⟩⟩
  cases choice
  · exact {
      Witness _ {_} pathPrefix _ := match pathPrefix with
        | .root _ => Fin (payload n + 1)
        | .down _ _ => Fin (payload n + 1) × Unit
      toFun t {_} _ _ _ := t = true
      extractRoot _ w := some w
      extractStep _ {_ _} pathPrefix _ _ w := by
        cases pathPrefix with
        | root => exact w.1
        | down _ tail => cases tail
      extractLeaf _ pathPrefix _ w := by
        cases pathPrefix with
        | down _ tail =>
          cases tail
          exact w
      emptyTranscript _ _ h := ⟨_, rfl, h⟩
      proverMove _ _ _ _ _ _ h := h
      fullTranscript _ _ _ _ h := h
    }
  · exact {
      Witness _ {_} pathPrefix _ := match pathPrefix with
        | .root _ => Fin (payload n + 1)
        | .down _ _ => Fin (payload n + 1) × Unit
      toFun t {_} _ _ _ := t = true
      extractRoot _ w := some w
      extractStep _ {_ _} pathPrefix _ _ w := by
        cases pathPrefix with
        | root => exact w.1
        | down _ tail => cases tail
      extractLeaf _ pathPrefix _ w := by
        cases pathPrefix with
        | down _ tail =>
          cases tail
          exact w
      emptyTranscript _ _ h := ⟨_, rfl, h⟩
      proverMove _ _ _ _ _ _ h := h
      fullTranscript _ _ _ _ h := h
    }

-- Disposition KC-135.
/-- The appended verifier is knowledge sound from a suffix stated over its own statement. -/
example :
    rbrKnowledgeSoundnessUsing oracleRoles combined (StmtIn := Stmt)
      (fun _ (_ : Nat) => False) validOutput
      ⟨combineDraw oracleRoles firstProtocolSpec suffix firstDraw fun path => secondDraw path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles firstProtocolSpec suffix (fun _ => 1)
        (fun _ _ => 1)) :=
  rbrKnowledgeSoundnessUsing_append_of_mid oracleRoles (T := fun _ => Bool)
    (fun _ tr₁ => bit tr₁.2.1)
    first_rbrKnowledgeSoundnessUsing
    (fun tr₁ => ⟨suffixState tr₁, fun _ _ _ _ _ _ => prEvent_le_one _⟩)
    (fun _ _ w => w) (fun _ _ _ w => w)
    (fun tr₁ stmt _ h => (firstVerifier_validAcceptance_iff stmt tr₁).2 h)
    (fun stmt tr₁ tr₂ _ h => (composed_validAcceptance_iff stmt
      (Generic.Transcript.append firstProtocolSpec suffix tr₁ tr₂)).1 h)

/-- An empty protocol used to check statement-indexed verifier composition. -/
abbrev indexedProtocolSpec : ProtocolSpec := .pure ⟨⟩

/-- A verifier that returns its input natural-number statement. -/
def indexedVerifier : Verifier OracleSpec.emptySpec indexedProtocolSpec Nat Nat where
  verify n _ := pure n

/-- The empty protocol has no challenge. -/
def indexedDraw : QueryImpl (challengeSpec plainRoles indexedProtocolSpec) ProbComp where
  toFun c := c.val.elim

/-- A standalone knowledge state function at statement `n`, with witness type `Fin (n + 1)`. -/
def indexedCertificate : KnowledgeStateFunction plainRoles indexedProtocolSpec Nat
    (fun n _ => Fin (n + 1)) (fun n => Fin (n + 1)) (fun _ _ => True)
    (fun n tr w => indexedVerifier.validAcceptanceWithImpl impl n tr
      (Set.ofPred fun _ => w.val ≤ n)) where
  Witness n {_} _ _ := Fin (payload n + 1)
  toFun _ {_} _ _ _ := True
  extractRoot _ w := some w
  extractStep _ {_ _} pathPrefix := nomatch pathPrefix
  extractLeaf _ _ _ w := w
  emptyTranscript _ _ _ := ⟨_, rfl, trivial⟩
  proverMove pathPrefix := nomatch pathPrefix
  fullTranscript _ _ _ _ _ := trivial

/-- The standalone verifier theorem quantifies statement-indexed input and output witnesses. -/
theorem indexed_standalone :
    rbrKnowledgeSoundnessUsing plainRoles indexedProtocolSpec (StmtIn := Nat)
      (fun n (_ : Fin (n + 1)) => True)
      (fun n tr (w : Fin (n + 1)) => indexedVerifier.validAcceptanceWithImpl impl n tr
        (Set.ofPred fun _ => w.val ≤ n))
      indexedDraw (fun _ => 0) :=
  ⟨indexedCertificate, fun _ _ _ pathPrefix => nomatch pathPrefix⟩

/-- Verifier composition uses the suffix's standalone theorem at its own statement and witness
family. Both witness maps are identities in the carrier selected by the statement. -/
theorem indexed_composed :
    rbrKnowledgeSoundnessUsing plainRoles
      (indexedProtocolSpec.append (fun _ => indexedProtocolSpec)) (StmtIn := Nat)
      (fun n (_ : Fin (n + 1)) => True)
      (fun n tr (w : Fin (n + 1)) =>
        (indexedVerifier.append (fun _ => indexedVerifier)).validAcceptanceWithImpl impl n tr
          (Set.ofPred fun _ => w.val ≤ n))
    ⟨combineDraw plainRoles indexedProtocolSpec (fun _ => indexedProtocolSpec) indexedDraw
      (fun _ => indexedDraw)⟩
    (combineDraw (m := fun _ => ℝ≥0∞) plainRoles indexedProtocolSpec (fun _ => indexedProtocolSpec)
      (fun _ => 0) (fun _ _ => 0)) := by
  apply rbrKnowledgeSoundnessUsing_append_of_mid plainRoles (T := fun _ => Nat)
    (protocol₁ := indexedProtocolSpec) (protocol₂ := fun _ => indexedProtocolSpec)
    (fun n _ => n) indexed_standalone (fun _ => indexed_standalone)
    (fun _ _ w => w) (fun _ _ _ w => w)
  · intro tr n w _
    rw [Verifier.validAcceptance_iff_support]
    exact ⟨(), n, (), by simp [indexedVerifier], Nat.le_of_lt_succ w.isLt⟩
  · intro n tr₁ tr₂ w h
    obtain ⟨_, _, _, _, _, _, _, _, _, hw⟩ := indexedVerifier.validAcceptance_append
      (fun _ => indexedVerifier) impl n tr₁ tr₂ _ h
    rw [Verifier.validAcceptance_iff_support]
    exact ⟨(), n, (), by simp [indexedVerifier], hw⟩

private abbrev indexedWorld : StatefulOracle unifSpec OracleSpec.emptySpec :=
  ⟨Unit, pure (), impl⟩

-- The public composition uses the same set of pairs on both sides of the seam.
example {A B C : Type} (input : Set (Nat × A)) (mid : Set (Nat × B)) (output : Set (Nat × C))
    (h₁ : indexedVerifier.rbrKnowledgeSoundnessUsing indexedWorld indexedDraw input mid 0)
    (h₂ : indexedVerifier.rbrKnowledgeSoundnessUsing indexedWorld indexedDraw mid output 0) :
    (indexedVerifier.append (fun _ => indexedVerifier)).rbrKnowledgeSoundnessUsing indexedWorld
      ⟨combineDraw plainRoles indexedProtocolSpec (fun _ => indexedProtocolSpec) indexedDraw
        (fun _ => indexedDraw)⟩
      input output
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles indexedProtocolSpec
        (fun _ => indexedProtocolSpec) 0 (fun _ => 0)) :=
  Verifier.rbrKnowledgeSoundnessUsing_append_of_pure indexedVerifier (fun _ => indexedVerifier)
    indexedWorld (fun n _ => n) (fun _ _ => rfl) h₁ (fun _ => h₂)

/-- One Boolean challenge. -/
abbrev challengeProtocolSpec : ProtocolSpec := .liftBind (.challenge Bool) fun _ => .pure ⟨⟩

/-- The middle claim after the challenge `c`: one after `true` and zero after `false`. -/
def bitClaim (c : Bool) : Nat := cond c 1 0

/-- A verifier that reads the challenge from its view and returns `bitClaim` of it. -/
def challengeVerifier :
    Verifier OracleSpec.emptySpec challengeProtocolSpec Unit Nat where
  verify _ v := pure (bitClaim v.1)

/-- The challenge is uniform. -/
def challengeDraw : QueryImpl (challengeSpec plainRoles challengeProtocolSpec) ProbComp where
  toFun
  | ⟨.inl _, _⟩ => ($ᵗ Bool : ProbComp Bool)
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The prefix output witnesses after the challenge `c` lie in `Fin (bitClaim c + 1)`, the
witness carrier of the suffix at the middle claim. The state is true everywhere. -/
def challengeCertificate : KnowledgeStateFunction plainRoles challengeProtocolSpec Unit
    (fun _ tr => Fin (bitClaim tr.1 + 1)) (fun _ => Unit) (fun _ _ => True)
    (fun stmt tr _ => challengeVerifier.validAcceptanceWithImpl impl stmt tr
      {t | t = bitClaim tr.1}) where
  Witness _ {_} pathPrefix history := match pathPrefix, history with
    | .root _, _ => Unit
    | .down _ _, history => Fin (bitClaim history.1.val + 1)
  toFun _ {_} _ _ _ := True
  extractRoot _ w := some w
  extractStep _ {_ _} pathPrefix _ _ _ := by
    cases pathPrefix with
    | root => exact ()
    | down _ tail => cases tail
  extractLeaf _ pathPrefix history w := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      exact w
  emptyTranscript _ _ _ := ⟨_, rfl, trivial⟩
  proverMove _ _ _ _ _ _ _ := trivial
  fullTranscript _ _ _ _ _ := trivial

/-- The challenge verifier is round-by-round knowledge sound with error zero. -/
theorem challenge_standalone :
    rbrKnowledgeSoundnessUsing plainRoles challengeProtocolSpec (StmtIn := Unit)
      (fun _ (_ : Unit) => True)
      (fun stmt tr (_ : Fin (bitClaim tr.1 + 1)) =>
        challengeVerifier.validAcceptanceWithImpl impl stmt tr {t | t = bitClaim tr.1})
      challengeDraw (fun _ => 0) :=
  ⟨challengeCertificate, fun _ a _ _ _ _ => by simp [challengeCertificate]⟩

/-- Verifier composition with an actual challenge. The challenge selects the middle claim, and
the suffix witness carrier `Fin (n + 1)` at that claim is the prefix output witness carrier. -/
theorem challenge_composed :
    rbrKnowledgeSoundnessUsing plainRoles
      (challengeProtocolSpec.append (fun _ => indexedProtocolSpec)) (StmtIn := Unit)
      (fun _ (_ : Unit) => True)
      (fun stmt tr (w : Fin (bitClaim tr.1 + 1)) =>
        (challengeVerifier.append (fun _ => indexedVerifier)).validAcceptanceWithImpl impl stmt tr
          (Set.ofPred fun _ => w.val ≤ bitClaim tr.1))
      ⟨combineDraw plainRoles challengeProtocolSpec (fun _ => indexedProtocolSpec) challengeDraw
        (fun _ => indexedDraw)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles challengeProtocolSpec
        (fun _ => indexedProtocolSpec) (fun _ => 0) (fun _ _ => 0)) := by
  apply rbrKnowledgeSoundnessUsing_append_of_mid plainRoles (T := fun _ => Nat)
    (protocol₁ := challengeProtocolSpec) (protocol₂ := fun _ => indexedProtocolSpec)
    (fun _ tr => bitClaim tr.1) challenge_standalone (fun _ => indexed_standalone)
    (fun _ _ w => w) (fun _ _ _ w => w)
  · intro tr stmt w _
    rw [Verifier.validAcceptance_iff_support]
    exact ⟨(), bitClaim tr.1, (), by simp [challengeVerifier], rfl⟩
  · intro stmt tr₁ tr₂ w h
    obtain ⟨_, _, _, _, _, _, _, _, _, hw⟩ := challengeVerifier.validAcceptance_append
      (fun _ => indexedVerifier) impl stmt tr₁ tr₂ _ h
    rw [Verifier.validAcceptance_iff_support]
    exact ⟨(), bitClaim tr₁.1, (), by simp [indexedVerifier], hw⟩

/-- The composite draw samples the only challenge uniformly. -/
example : combineDraw plainRoles challengeProtocolSpec (fun _ => indexedProtocolSpec) challengeDraw
    (fun _ => indexedDraw) ⟨.inl ⟨⟩, rfl⟩ = ($ᵗ Bool : ProbComp Bool) := rfl

/-- A shared counter for checking the ambient state at a composition boundary. -/
abbrev counterSpec : OracleSpec Unit := Unit →ₒ Nat

/-- Each counter read returns its old value and increments the state. -/
def counterHandler : QueryImpl counterSpec (StateT Nat ProbComp) where
  toFun _ := do
    let n ← get
    set (n + 1)
    pure n

/-- The prefix returns the counter value that it reads. -/
def counterFirst : Verifier counterSpec indexedProtocolSpec Unit Nat where
  verify _ _ := OptionT.mk do
    let n ← liftM (counterSpec.query ())
    pure (some n)

/-- The suffix accepts only if it reads the successor of the prefix result. -/
def counterSecond : Verifier counterSpec indexedProtocolSpec Nat Nat where
  verify n _ := OptionT.mk do
    let next ← liftM (counterSpec.query ())
    pure (if next = n + 1 then some next else none)

/-- Decomposing the accepted composite retains state one at the seam, rather than choosing
an unrelated state for the suffix. -/
example : ∃ mid between,
    (some mid, between) ∈ support ((simulateQ counterHandler
      (counterFirst.verify () ⟨⟩).run).run 0) ∧
    (some 1, 2) ∈ support ((simulateQ counterHandler
      (counterSecond.verify mid ⟨⟩).run).run between) ∧
    between = 1 := by
  have hc : (some 1, 2) ∈ support ((simulateQ counterHandler
      ((counterFirst.append (fun _ => counterSecond)).verify () ⟨⟩).run).run 0) := by
    change (some 1, 2) ∈ support (pure (some 1, 2) : ProbComp (Option Nat × Nat))
    simp
  obtain ⟨mid, between, hp, hs⟩ := counterFirst.support_append (fun _ => counterSecond)
    counterHandler () ⟨⟩
    0 2 1 hc
  have hb : between = 1 := by
    change (some mid, between) ∈ support (pure (some 0, 1) : ProbComp (Option Nat × Nat)) at hp
    have hp' : (some mid, between) = (some 0, 1) := by simpa using hp
    exact congrArg Prod.snd hp'
  exact ⟨mid, between, hp, hs, hb⟩

/-- An empty oracle specification with a higher-universe index and ordinary response types. -/
abbrev largeSpec : OracleSpec.{1, 0} PEmpty.{2} := fun _ => PUnit

/-- A counter implementation in a monad whose result universe is larger than its input universe. -/
def largeCounterHandler : QueryImpl counterSpec (StateT Nat (OracleComp largeSpec)) where
  toFun _ := do
    let n ← get
    set (n + 1)
    pure n

/-- The decision-fold lemma permits an independently larger target monad universe. -/
example : ((simulateQ largeCounterHandler
    ((counterFirst.append (fun _ => counterSecond)).verify () ⟨⟩).run).run 0) =
      (pure (some 1, 2) : OracleComp largeSpec (Option Nat × Nat)) := by
  rw [Verifier.simulateQ_append_run]
  rfl

-- Disposition KC-312.
/-- Empty message carriers and empty witnesses need no fabricated message or witness. -/
def emptyState : KnowledgeStateFunction plainRoles
    (.liftBind (.message Empty) fun _ => .pure ⟨⟩ : ProtocolSpec) Unit (fun _ _ => Empty) (fun _ =>
      Empty) (fun _ _ => False) (fun _ _ _ => True) where
  Witness _ {_} _ _ := Empty
  toFun _ {_} _ _ _ := False
  extractRoot _ w := some w
  extractStep _ {_ _} pathPrefix _ x _ := by
    cases pathPrefix with
    | root => exact Empty.elim x
    | down _ tail => cases tail
  extractLeaf _ _ _ w := w
  emptyTranscript _ _ h := ⟨_, rfl, h⟩
  proverMove _ _ _ _ _ _ h := h
  fullTranscript _ _ _ w _ := w.elim

end Interactive.KnowledgeCompositionTests

run_cmd do
  for decl in [``Interactive.KnowledgeStateFunction.extractAlong_append,
      ``Interactive.KnowledgeStateFunction.toFun_leafWitness_append,
      ``Interactive.KnowledgeStateFunction.BoundedAt.condition,
      ``Interactive.KnowledgeStateFunction.BoundedAt.comap,
      ``Interactive.KnowledgeStateFunction.BoundedAt.restrictOutput,
      ``Interactive.KnowledgeStateFunction.BoundedAt.weakenInput,
      ``Interactive.KnowledgeStateFunction.BoundedAt.append,
      ``Interactive.KnowledgeStateFunction.LocallyBounded.append,
      ``Interactive.rbrKnowledgeSoundnessUsing_append,
      ``Interactive.rbrKnowledgeSoundnessUsing_append_of_mid,
      ``Interactive.KnowledgeStateFunction.extraction_failure_implies_badChallengeAlong,
      ``Interactive.Verifier.validAcceptance_append,
      ``Interactive.OracleVerifier.validAcceptance_append,
      ``Interactive.Verifier.rbrKnowledgeSoundnessUsing_append,
      ``Interactive.Verifier.rbrKnowledgeSoundnessUsing_append_of_pure,
      ``Interactive.KnowledgeCompositionTests.indexed_standalone,
      ``Interactive.KnowledgeCompositionTests.indexed_composed,
      ``Interactive.KnowledgeCompositionTests.observed_eq,
      ``Interactive.KnowledgeCompositionTests.composed_export_eq,
      ``Interactive.KnowledgeCompositionTests.composite_leafWitness,
      ``Interactive.KnowledgeCompositionTests.composite_leaf_iff,
      ``Interactive.KnowledgeCompositionTests.compositeState_extractAlong,
      ``Interactive.KnowledgeCompositionTests.composed_rbrKnowledgeSoundnessUsing,
      ``Interactive.OracleVerifier.rbrKnowledgeSoundnessUsing_iff,
      ``Interactive.KnowledgeCompositionTests.challenge_standalone,
      ``Interactive.KnowledgeCompositionTests.challenge_composed,
      ``Interactive.KnowledgeStateFunction.extractFrom_comap,
      ``Interactive.KnowledgeStateFunction.extractAlong_comap,
      ``Interactive.KnowledgeStateFunction.extractAlong_weakenInput] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
