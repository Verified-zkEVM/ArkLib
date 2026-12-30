/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.Implications.RoundByRound
import ArkLib.Interactive.Security.StateRestoration.MeasuredOfRoundByRound
import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound
import VCVio.OracleComp.QueryTracking.MeasuredProgram
import ArkLibTest.Interactive.Security

/-!
Round-by-round soundness implies soundness: the general statements for plain and oracle
verifiers, the averaged-prefix bound with a node chosen by a possibly failing author, the
one-challenge coin protocol, and a two-challenge protocol bounded through the uniform corollary.
-/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens OracleComp
open PFunctor.FreeM (MeasuredProgram BudgetedProgram)
open MeasureTheory
open scoped ENNReal


-- These ordinary imports expose both non-adaptive specialization lemmas for plain verifiers.
#check Verifier.nonAdaptiveSoundness_iff_nonAdaptiveSoundnessWithRun
#check Verifier.validAcceptance_iff_validAcceptanceWithRun

#check runPrefixChallenges_eq_run
#check prEvent_runPrefixChallenges_le
#check prEvent_runPrefixChallenges_soundness

namespace Interactive.ImplicationsTests

open Interaction

open Interactive.SecurityTests

/-! ### The general statements -/

-- Disposition S2: soundness-implication-disposition.md#soundnesslean.
example {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) [Nonempty world.State]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (h : V.rbrSoundnessUsing world.impl inputLanguage outputLanguage draw ε) :
    V.nonAdaptiveSoundness (world.prod (.ofStateless draw)) inputLanguage outputLanguage
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) ∧
    V.nonAdaptiveSoundness (world.prod (.ofStateless draw)) inputLanguage outputLanguage
      (∑' c, ε c) :=
  ⟨Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing h,
    Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_tsum h⟩

-- Disposition S3: soundness-implication-disposition.md#soundnesslean.
example {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) [Nonempty world.State]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp) (e : ℝ≥0∞) (k : ℕ)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k)
    (h : V.rbrSoundnessUsing world.impl inputLanguage outputLanguage draw fun _ => e) :
    V.nonAdaptiveSoundness (world.prod (.ofStateless draw)) inputLanguage outputLanguage (k • e) :=
  Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform h (fun _ => le_rfl) hcount

-- Disposition S2, oracle form: soundness-implication-disposition.md#soundnesslean.
example {I : Type} {StmtIn : Type}
    {protocol : OracleProtocolSpec} {StmtOut : Type} {A : I → Type}
    {O : ∀ i, OracleInterface (A i)}
    {outputOracles : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut (.ofIndexed A O) outputOracles)
    (inputLanguage : Set (StmtIn × (∀ i, A i)))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
    (h : V.rbrSoundnessUsing inputLanguage outputLanguage draw ε) :
    V.nonAdaptiveSoundness (.ofStateless draw) inputLanguage outputLanguage
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) ∧
    V.nonAdaptiveSoundness (.ofStateless draw) inputLanguage outputLanguage (∑' c, ε c) :=
  ⟨OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing h,
    OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_tsum h⟩

-- Disposition S3, oracle form: soundness-implication-disposition.md#soundnesslean.
example {I : Type} {StmtIn : Type}
    {protocol : OracleProtocolSpec} {StmtOut : Type} {A : I → Type}
    {O : ∀ i, OracleInterface (A i)}
    {outputOracles : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut (.ofIndexed A O) outputOracles)
    (inputLanguage : Set (StmtIn × (∀ i, A i)))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp) (e : ℝ≥0∞) (k : ℕ)
    (hcount : ∀ path, (challengeNodesOn oracleRoles protocol path).card ≤ k)
    (h : V.rbrSoundnessUsing inputLanguage outputLanguage draw fun _ => e) :
    V.nonAdaptiveSoundness (.ofStateless draw) inputLanguage outputLanguage (k • e) :=
  OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform h (fun _ => le_rfl) hcount

-- The oracle implication takes any input bundle, as `OracleVerifier.run` does; the examples above
-- specialize it to an indexed bundle built by `OracleBundle.ofIndexed`.
example {StmtIn : Type}
    {protocol : OracleProtocolSpec} {StmtOut : Type}
    {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (inputLanguage : Set (StmtIn × inputOracles.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
    (h : V.rbrSoundnessUsing inputLanguage outputLanguage draw ε) :
    V.nonAdaptiveSoundness (.ofStateless draw) inputLanguage outputLanguage (∑' c, ε c) :=
  OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_tsum h

-- The oracle conclusion is the model soundness of the non-adaptive oracle model, with acceptance
-- read from the verdict and the output oracle data of the outcome.
example {I : Type} {StmtIn : Type}
    {protocol : OracleProtocolSpec} {StmtOut : Type} {A : I → Type}
    {O : ∀ i, OracleInterface (A i)}
    {outputOracles : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut (.ofIndexed A O) outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    (inputLanguage : Set (StmtIn × (∀ i, A i)))
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles))
    (ε : ℝ≥0∞) :
    V.nonAdaptiveSoundness oracle inputLanguage outputLanguage ε ↔
      ∀ ProverOut : OracleTranscript protocol → Type,
        (V.nonAdaptiveModel (ProverOut := ProverOut) oracle).soundness inputLanguage outputLanguage
          (fun obs => obs.2.2) ε :=
  V.nonAdaptiveSoundness_iff_nonAdaptiveModel oracle inputLanguage outputLanguage ε

-- Disposition R1: soundness-implication-disposition.md#roundbyroundlean.
example {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly) {protocol : FreeM P PUnit}
    {StmtIn : Type}
    {language : Set StmtIn} {accepts : StmtIn → Generic.Transcript roles protocol → Prop}
    (F : StateFunction roles protocol StmtIn language accepts) (stmt : StmtIn)
    (hlang : stmt ∉ language) (tr : Generic.Transcript roles protocol)
    (hacc : accepts stmt tr) :
    EscapeAlong roles protocol (fun pathPrefix history => F.toFun pathPrefix history stmt) tr :=
  F.escapeAlong roles hlang hacc

-- Disposition S4: soundness-implication-disposition.md#soundnesslean.
example {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly) {protocol : FreeM P PUnit}
    {StmtIn : Type}
    {language : Set StmtIn} {accepts : StmtIn → Generic.Transcript roles protocol → Prop}
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp) (ε : ChallengeNode roles protocol →
      ℝ≥0∞)
    (F : StateFunction roles protocol StmtIn language accepts) (stmt : StmtIn)
    (hF : ∀ (a : P.A) (next : P.B a → FreeM P PUnit)
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
      (history : PartialTranscriptAt roles pathPrefix),
      Pr{let x ← sampleAt roles draw pathPrefix h}[¬ F.toFun pathPrefix history stmt ∧
        F.toFun (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history x) stmt] ≤ ε (spineChallenge roles
            pathPrefix h))
    {α : Type} (author : OptionT ProbComp α) (select : α → ReceiverPrefix roles protocol) (e : ℝ≥0∞)
    (hselect : ∀ y, ε (select y).node ≤ e) :
    Pr{let flip ← (author >>= fun y =>
      (select y).Flips roles (fun pathPrefix history => F.toFun pathPrefix history stmt) <$>
        OptionT.lift (sampleAt roles draw (select y).spine (select y).receiver))}[flip] ≤ e :=
  flip_random_prefix_le roles (fun pathPrefix history => F.toFun pathPrefix history stmt)
    draw ε hF author select
    hselect

-- Disposition S4 also covers a fixed receiver node and a nonfailing prefix author.
example {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly) {protocol : FreeM P PUnit}
    {StmtIn : Type}
    {language : Set StmtIn} {accepts : StmtIn → Generic.Transcript roles protocol → Prop}
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp) (ε : ChallengeNode roles protocol →
      ℝ≥0∞)
    (F : StateFunction roles protocol StmtIn language accepts) (stmt : StmtIn)
    (hF : ∀ (a : P.A) (next : P.B a → FreeM P PUnit)
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
      (history : PartialTranscriptAt roles pathPrefix),
      Pr{let x ← sampleAt roles draw pathPrefix h}[¬ F.toFun pathPrefix history stmt ∧
        F.toFun (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history x) stmt] ≤ ε (spineChallenge roles
            pathPrefix h))
    {a : P.A} {next : P.B a → FreeM P PUnit} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
    (h : owner roles a = .receiver) {α : Type} (author : ProbComp α)
    (prefixOf : α → PartialTranscriptAt roles pathPrefix) :
    Pr{let y ← author; let x ← sampleAt roles draw pathPrefix h}[¬ F.toFun pathPrefix (prefixOf y)
      stmt ∧
      F.toFun (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix (prefixOf y) x) stmt] ≤ ε (spineChallenge roles
          pathPrefix h) :=
  flip_random_history_le roles (fun pathPrefix history => F.toFun pathPrefix history stmt)
    draw pathPrefix h
    (hF a next pathPrefix h) author prefixOf

/-! ### An author choosing between two challenge nodes

A public bit selects one of two challenge nodes. A possibly failing author of the bit selects the
node, so the selected node varies with the author's output.
-/

/-- A public bit, then a challenge in `Fin 4` below either value of the bit. -/
abbrev branchy : ProtocolSpec :=
  .liftBind (.message Bool) fun _ => .liftBind (.challenge (Fin 4)) fun _ => .pure ⟨⟩

/-- The challenge node below the public bit `b`, with the bit as its full prefix. -/
def afterBit (b : Bool) : ReceiverPrefix plainRoles branchy where
  pos := .challenge (Fin 4)
  next _ := .pure ⟨⟩
  spine := .down b (.root _)
  receiver := rfl
  history := ⟨⟨b, rfl⟩, ⟨⟩⟩

/-- The two values of the bit select different challenge nodes. -/
theorem afterBit_node_ne : (afterBit true).node ≠ (afterBit false).node := by
  intro h
  have h' := congrArg Subtype.val h
  injection h' with h'
  injection h' with h'
  cases h'

-- Disposition S4 also permits the selected node to depend on the author's output.
example
    (G : ∀ {t : ProtocolSpec}, (pathPrefix : Cursor.Spine branchy t) →
      PartialTranscriptAt plainRoles
      pathPrefix → Prop)
    (draw : QueryImpl (challengeSpec plainRoles branchy) ProbComp)
    (ε : ChallengeNode plainRoles branchy → ℝ≥0∞)
    (hlocal : ∀ (a : PlainPos) (next : PlainPoly.B a → ProtocolSpec)
      (pathPrefix : Cursor.Spine branchy (.liftBind a next)) (h : owner plainRoles a = .receiver)
      (history : PartialTranscriptAt plainRoles pathPrefix),
      Pr{let x ← sampleAt plainRoles draw pathPrefix h}[¬ G pathPrefix history ∧
        G (pathPrefix.comp (.down (plainRoles.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc plainRoles pathPrefix history x)] ≤ ε (spineChallenge
            plainRoles pathPrefix h))
    (author : OptionT ProbComp Bool) (e : ℝ≥0∞) (htrue : ε (afterBit true).node ≤ e)
    (hfalse : ε (afterBit false).node ≤ e) :
    Pr{let flip ← (author >>= fun b => (afterBit b).Flips plainRoles G <$>
      OptionT.lift (sampleAt plainRoles draw (afterBit b).spine (afterBit b).receiver))}[flip] ≤
        e :=
  flip_random_prefix_le plainRoles G draw ε hlocal author afterBit fun b => by
    cases b
    · exact hfalse
    · exact htrue

/-! ### The coin protocol

Its single challenge node has error one half, so a false statement is accepted with probability
at most one half from every initial counter distribution.
-/

/-- Every path of the coin protocol meets at most one challenge node. -/
theorem coin_card (path : Path SecurityTests.coin) :
    (challengeNodesOn plainRoles SecurityTests.coin path).card ≤ 1 := by
  rcases path with ⟨⟨⟩, ⟨⟩⟩
  rfl

example (init : ProbComp Nat) :
    coinVerifier.nonAdaptiveSoundness ((StatefulOracle.mk _ init tick).prod (.ofStateless draw))
      boolRelation.language anyOutput.language (1 / 2) := by
  simpa only [one_nsmul] using
    Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform
      (world := ⟨_, init, tick⟩) coin_rbrSoundnessUsing
      (fun _ => le_rfl) coin_card

/-! ### State restoration for the coin protocol -/

private local instance : DecidableEq (ChallengeNode plainRoles SecurityTests.coin) := by
  rintro ⟨(_ | ⟨_, tail⟩), _⟩ ⟨(_ | ⟨_, other⟩), _⟩
  · exact isTrue rfl
  · exact other.elim
  · exact tail.elim
  · exact tail.elim

private local instance (c : ChallengeNode plainRoles SecurityTests.coin) :
    SampleableType (challengeSpec plainRoles SecurityTests.coin c) :=
  match c with
  | ⟨.inl _, _⟩ => inferInstanceAs (SampleableType Bool)
  | ⟨.inr ⟨_, tail⟩, _⟩ => tail.elim

private theorem coin_draw_eq_uniform :
    draw = uniformSampleImpl (spec := challengeSpec plainRoles SecurityTests.coin) := by
  apply QueryImpl.ext
  rintro ⟨(_ | ⟨_, tail⟩), _⟩
  · rfl
  · exact tail.elim

private def coinCounts :
    ℕ ⊕ (Unit ⊕ (Bool × ChallengeNode plainRoles SecurityTests.coin)) → Prop
  | .inr (.inr _) => True
  | _ => False

private instance : DecidablePred coinCounts
  | .inl _ | .inr (.inl _) => isFalse id
  | .inr (.inr _) => isTrue trivial

/-- For the coin protocol, the SR soundness error is at most `(Q + 1) / 2`. -/
example (init : ProbComp Nat) (Q : ℕ) :
    coinVerifier.srSoundness (StatefulOracle.mk _ init tick) coinCounts
      boolRelation.language anyOutput.language
      Q ((Q + 1) * (1 / 2)) := by
  have hrbr := coin_rbrSoundnessUsing
  rw [coin_draw_eq_uniform] at hrbr
  simpa only [Nat.cast_add, Nat.cast_one] using
    Verifier.srSoundness_of_rbrSoundness_uniform (world := ⟨_, init, tick⟩)
      (counts := coinCounts) (Q := Q) (k := 1) hrbr (fun _ => trivial)
      (fun _ => le_rfl) coin_card

/-- The coin protocol has SR knowledge error at most `(Q + 1) / 2`. -/
example (init : ProbComp Nat) (Q : ℕ) :
    coinVerifier.srKnowledgeSoundness (StatefulOracle.mk _ init tick) coinCounts
      boolRelation anyOutput
      (fun obs : SROutcome counter Bool SecurityTests.coin (fun _ _ => Option Nat) Nat =>
        obs.verdict)
      (fun _ _ _ _ out => out) (fun _ _ _ _ => ()) Q ((Q + 1) * (1 / 2)) := by
  have hrbr := coin_rbrKnowledgeSoundnessUsing
  rw [coin_draw_eq_uniform] at hrbr
  simpa only [Nat.cast_add, Nat.cast_one] using
    Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform
      (V := coinVerifier) (world := ⟨_, init, tick⟩) (inputRelation := boolRelation)
        (outputRelation := anyOutput)
      (counts := coinCounts) (Q := Q) (k := 1) (WitOut := fun _ _ => Unit)
      (statement := fun obs : SROutcome counter Bool SecurityTests.coin
        (fun _ _ => Option Nat) Nat => obs.verdict)
      (witness := fun _ _ _ _ out => out) (readWitness := fun _ _ _ _ => ())
      hrbr (fun _ _ w => some w) (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) (fun _ => trivial)
      (fun _ => le_rfl) coin_card

private def challengeVerdict : Verifier counter SecurityTests.coin Bool Bool where
  verify _ view := pure view.1

private def unitRelation : Set (Bool × Unit) := Set.univ

private def challengeOutput : Set (Bool × Unit) := unitRelation

private def challengeRel (_ : Bool) (tr : Transcript SecurityTests.coin)
    (verdict : Bool) (_ : Unit) : Prop :=
  verdict = tr.1

private theorem challengeVerdict_rbrKnowledgeSoundness :
    challengeVerdict.rbrKnowledgeSoundness tick
      (fun stmt wit => (stmt, wit) ∈ unitRelation)
      challengeRel (fun _ => 0) := by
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

/-- The coin verifier that returns its Boolean challenge has zero SR knowledge error.
The SR output relation permits either Boolean, while the RBR relation requires the verdict to
equal the challenge in the completed transcript. -/
example (init : ProbComp Nat) (Q : ℕ) :
    challengeVerdict.srKnowledgeSoundness (StatefulOracle.mk _ init tick) coinCounts
      unitRelation challengeOutput
      (fun obs : SROutcome counter Bool SecurityTests.coin (fun _ _ => Unit) Bool =>
        obs.verdict)
      (fun _ _ _ _ _ => some ()) (fun _ _ _ _ => ()) Q 0 := by
  simpa only [mul_zero] using
    Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness_uniform
      (world := ⟨_, init, tick⟩) (counts := coinCounts) (inputRelation := unitRelation)
      (outputRelation := challengeOutput) (Out := fun _ _ => Unit)
      (WitOut := fun _ _ => Unit) (Q := Q) (k := 1)
      (statement := SROutcome.verdict) (witness := fun _ _ _ _ _ => some ())
      (readWitness := fun _ _ _ _ => ()) challengeVerdict_rbrKnowledgeSoundness
      (fun _ _ w => some w) (by
        intro stmt tr t w h _
        obtain ⟨st, verdict, final, hrun, rfl⟩ :=
          (challengeVerdict.validAcceptance_iff_support tick stmt tr _).mp h
        change (some verdict, final) ∈ support (pure (some tr.1, st) : ProbComp _) at hrun
        rw [support_pure, Set.mem_singleton_iff] at hrun
        exact ⟨(), rfl, Option.some.inj (congrArg Prod.fst hrun)⟩) (fun _ => trivial)
      (fun _ => le_rfl) coin_card

/-! ### Measured state restoration for `challengeVerdict`

The state function of `challengeVerdict_rbrKnowledgeSoundness` with uncharged stages, and a
decoder that charges one instruction, instantiate
`Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness_uniform`: one extractor has
error `0` at every query budget, and every path of its program costs one instruction. Evaluating
the per-kind counts at the one kind maps the form to `ℕ`.
-/

/-- The state function of `challengeVerdict_rbrKnowledgeSoundness`, with uncharged stages. -/
private def challengeVerdictState :
    MeasuredKnowledgeStateFunction Unit plainRoles SecurityTests.coin Bool (fun _ _ => Unit)
      (fun _ => Unit) (fun stmt wit => (stmt, wit) ∈ unitRelation)
      (fun stmt tr wit => challengeVerdict.validAcceptance tick stmt tr
        (Set.ofPred fun t => challengeRel stmt tr t wit)) :=
  let F : KnowledgeStateFunction plainRoles SecurityTests.coin Bool (fun _ _ => Unit)
      (fun _ => Unit) (fun stmt wit => (stmt, wit) ∈ unitRelation)
      (fun stmt tr wit => challengeVerdict.validAcceptance tick stmt tr
        (Set.ofPred fun t => challengeRel stmt tr t wit)) := {
    Witness := fun _ {_} _ _ => Unit
    toFun := fun _ {_} _ _ _ => True
    extractRoot := fun _ _ => some ()
    extractStep := fun _ {_ _} _ _ _ _ => ()
    extractLeaf := fun _ _ _ _ => ()
    emptyTranscript := fun _ _ _ => ⟨(), rfl, trivial⟩
    proverMove := fun {_ _} _ _ _ _ _ _ _ => trivial
    fullTranscript := fun _ _ _ _ _ => trivial }
  { F with stages := KnowledgeStateFunction.MeasuredStages.zero F }

private theorem challengeVerdictState_bounded :
    challengeVerdictState.LocallyBounded
      (challengeQueryImpl plainRoles SecurityTests.coin) (fun _ => 0) := by
  intro _ _ _ _ _ _
  simp only [challengeVerdictState, KnowledgeStateFunction.badChallenge, not_true_eq_false,
    false_and, exists_false, Set.ofPred_false]
  exact (prEvent_eq_zero_of_forall_mem_support _ _ fun _ _ h => h).trans_le zero_le

/-- One charged instruction with a trivial response. -/
private def tickSpec (_ : Unit) : OracleSpec Unit := fun _ => Unit

/-- Decoding that returns the witness after one charged instruction. -/
private def tickDecode : MeasuredProgram Unit (Option Unit) (Unit → ℕ) where
  View := Unit
  view := id
  Op := Unit
  spec := tickSpec
  program v := do
    let _ ← liftM (OracleSpec.query (spec := tickSpec v) ())
    return some v
  answer _ := fun _ => ()
  cost := fun _ _ => 1

/-- The decoder as a budgeted program with a budget of one instruction. -/
private def tickDecodeBudgeted : BudgetedProgram (fun w : Unit => some w) (Unit → ℕ) :=
  ⟨tickDecode, 1, fun _ => rfl,
    MeasuredProgram.costAtMost_of_runAdd_le _ 1 (fun _ _ _ => rfl) (fun _ _ => le_rfl)⟩

/-- The extractor of `challengeVerdictState` is measured SR knowledge sound for
`challengeVerdict` with error `0` at every query budget, and every completed path of its program
costs at most one instruction: the decoder's. -/
private theorem challengeVerdict_srKnowledgeSoundnessWithResources (init : ProbComp Nat) :
    challengeVerdict.srKnowledgeSoundnessWithResources (StatefulOracle.mk _ init tick)
      coinCounts unitRelation challengeOutput (Out := fun _ _ => Unit) SROutcome.verdict
      (fun _ _ _ _ _ => some ()) (fun _ _ _ _ => ())
      (challengeVerdictState.srExtractor fun _ _ w => some w) (fun _ => 0)
      (challengeVerdictState.srProgram fun _ _ => tickDecodeBudgeted) (fun _ _ => 1) := by
  simpa only [mul_zero, smul_zero, add_zero, zero_add] using
    Verifier.srKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundness_uniform
      (world := ⟨_, init, tick⟩) (counts := coinCounts) (inputRelation := unitRelation)
      (outputRelation := challengeOutput) (Out := fun _ _ => Unit)
      (WitOut := fun _ _ => Unit) (k := 1) (e := 0) (moves := 1)
      (decodeBound := fun _ => 1)
      (statement := SROutcome.verdict) (witness := fun _ _ _ _ _ => some ())
      (readWitness := fun _ _ _ _ => ()) challengeVerdictState challengeVerdictState_bounded
      (KnowledgeStateFunction.MeasuredStages.zero_budgetAtMost _) (fun _ _ w => some w)
      (fun _ _ => tickDecodeBudgeted) (fun _ _ => le_rfl)
      (by rintro ⟨_, ⟨⟩⟩; exact le_rfl) (by
        intro stmt tr t w h _
        obtain ⟨st, verdict, final, hrun, rfl⟩ :=
          (challengeVerdict.validAcceptance_iff_support tick stmt tr _).mp h
        change (some verdict, final) ∈ support (pure (some tr.1, st) : ProbComp _) at hrun
        rw [support_pure, Set.mem_singleton_iff] at hrun
        exact ⟨(), rfl, Option.some.inj (congrArg Prod.fst hrun)⟩) (fun _ => trivial)
      (fun _ => le_rfl) coin_card

/-- The evaluation of the per-kind counts at the one kind maps the measured form to `ℕ`, the
total number of instructions. With the same extractor, every completed path of the mapped program
costs at most one instruction. -/
example (init : ProbComp Nat) :
    challengeVerdict.srKnowledgeSoundnessWithResources (StatefulOracle.mk _ init tick)
      coinCounts unitRelation challengeOutput (Out := fun _ _ => Unit) SROutcome.verdict
      (fun _ _ _ _ _ => some ()) (fun _ _ _ _ => ())
      (challengeVerdictState.srExtractor fun _ _ w => some w) (fun _ => 0)
      (fun stmt path view => (challengeVerdictState.srProgram (fun _ _ => tickDecodeBudgeted)
        stmt path view).mapCost (Pi.evalAddMonoidHom (fun _ : Unit => ℕ) ()))
      (fun _ _ => 1) :=
  (challengeVerdict_srKnowledgeSoundnessWithResources init).mapCost _ fun _ _ h => h ()

/-- info: 'Interactive.Verifier.srKnowledgeSoundnessWithResources.mapCost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Verifier.srKnowledgeSoundnessWithResources.mapCost

/-! ### A two-challenge protocol

The verifier accepts a true statement, or a zero among two uniform challenges in `Fin 4`. Each
challenge node has error one quarter, and every path meets two of them.
-/

/-- Two challenges in `Fin 4`, one after the other. -/
abbrev twoChallenges : ProtocolSpec :=
  .liftBind (.challenge (Fin 4)) fun _ => .liftBind (.challenge (Fin 4)) fun _ => .pure ⟨⟩

/-- Whether a challenge is zero. -/
def isZero (x : Fin 4) : Bool := x == 0

/-- Each of the two challenges is drawn uniformly from `Fin 4`. -/
def drawTwo : QueryImpl (challengeSpec plainRoles twoChallenges) ProbComp where
  toFun
  | ⟨.inl _, _⟩ => (show ProbComp (Fin 4) from $ᵗ Fin 4)
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => (show ProbComp (Fin 4) from $ᵗ Fin 4)
  | ⟨.inr ⟨_, .inr ⟨_, i⟩⟩, _⟩ => i.elim

/-- Accepts a true statement or a zero challenge, with the counter reading. -/
def twoVerifier : Verifier counter twoChallenges Bool Nat where
  verify stmt v := OptionT.mk do
    let n ← liftM (counter.query ())
    pure (if (stmt || isZero v.1 || isZero v.2.1) = true then some n else none)

/-- Every natural-number claim at a two-challenge path is valid, with a unit witness. -/
def twoOutput : Set (Nat × Unit) := Set.univ

/-- The two-challenge verifier accepts exactly a true statement or a zero challenge. -/
theorem twoVerifier_validAcceptance_iff (stmt : Bool) (tr : Transcript twoChallenges) :
    twoVerifier.validAcceptance tick stmt tr
      twoOutput.language ↔
      (stmt || isZero tr.1 || isZero tr.2.1) = true := by
  rcases tr with ⟨x, y, ⟨⟩⟩
  have key : ∀ st, (simulateQ tick (twoVerifier.verify stmt
      ⟨x, y, ⟨⟩⟩).run).run' st =
        pure (if (stmt || isZero x || isZero y) = true then some st else none) :=
    fun _ => rfl
  simp only [Verifier.validAcceptance, key, evalDist_pure]
  by_cases hb : (stmt || isZero x || isZero y) = true
  · simp [hb, twoOutput]
  · simp [hb]

/-- The state records whether the statement or a challenge drawn so far makes acceptance
certain. -/
def twoState : StateFunction plainRoles twoChallenges Bool
    (boolRelation.language) (fun stmt tr => twoVerifier.validAcceptance tick stmt tr
      twoOutput.language) where
  toFun {_} pathPrefix history stmt := match pathPrefix, history with
    | .root _, _ => stmt = true
    | .down _ (.root _), history => (stmt || isZero history.1.val) = true
    | .down _ (.down _ _), history => (stmt || isZero history.1.val ||
      isZero history.2.1.val) = true
  emptyTranscript _ h := (Set.mem_language_iff _ _).mpr ⟨(), h⟩
  proverMove pathPrefix _ _ h := by
    cases pathPrefix with
    | root => exact nomatch h
    | down _ tail =>
      cases tail with
      | root => exact nomatch h
      | down _ tail => cases tail
  fullTranscript pathPrefix history stmt h := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down _ tail =>
        cases tail
        rcases history with ⟨⟨x, _⟩, ⟨y, _⟩, ⟨⟩⟩
        rw [twoVerifier_validAcceptance_iff]
        exact h

/-- A uniform draw from `Fin 4` is zero with probability one quarter. -/
theorem uniform_zero : 𝒟[($ᵗ Fin 4 : ProbComp (Fin 4))] {0} = 1 / 4 := by
  rw [SampleableType.evalDist_uniformSample_singleton, Fintype.card_fin, one_div]
  rfl

/-- The two-challenge verifier is round-by-round sound with error one quarter at each node. -/
theorem two_rbrSoundnessUsing :
    twoVerifier.rbrSoundnessUsing tick boolRelation.language twoOutput.language drawTwo
      (fun _ => 1 / 4) := by
  refine ⟨twoState, ?_⟩
  intro stmt _ a next pathPrefix h history
  cases pathPrefix with
  | root =>
    change Pr{let x ← id <$> ($ᵗ Fin 4 : ProbComp (Fin 4))}[_] ≤ _
    rw [LawfulFunctor.id_map]
    refine le_trans (prEvent_mono _ _ (fun x => x = 0) fun x hx => ?_) ?_
    · obtain ⟨hstmt, hx⟩ := hx
      change ¬ stmt = true at hstmt
      change (stmt || isZero x) = true at hx
      cases stmt
      · simpa [isZero] using hx
      · exact absurd rfl hstmt
    · rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_fin, one_div]
      rfl
  | down b tail =>
    cases tail with
    | root =>
      change Pr{let y ← id <$> ($ᵗ Fin 4 : ProbComp (Fin 4))}[_] ≤ _
      rw [LawfulFunctor.id_map]
      refine le_trans (prEvent_mono _ _ (fun y => y = 0) fun y hy => ?_) ?_
      · obtain ⟨hprev, hy⟩ := hy
        rcases history with ⟨⟨x, _⟩, ⟨⟩⟩
        change ¬ (stmt || isZero x) = true at hprev
        change (stmt || isZero x || isZero y) = true at hy
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hprev
        simp only [hprev.1, hprev.2, Bool.or_false, Bool.false_or] at hy
        simpa [isZero] using hy
      · rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_fin, one_div]
        rfl
    | down _ tail => cases tail

/-- Every path of the two-challenge protocol meets at most two challenge nodes. -/
theorem two_card (path : Path twoChallenges) :
    (challengeNodesOn plainRoles twoChallenges path).card ≤ 2 := by
  rcases path with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
  rfl

example (init : ProbComp Nat) :
    twoVerifier.nonAdaptiveSoundness ((StatefulOracle.mk _ init tick).prod (.ofStateless drawTwo))
      boolRelation.language twoOutput.language (2 • (1 / 4)) :=
  Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform two_rbrSoundnessUsing (fun _ => le_rfl)
    two_card

private local instance : DecidableEq (ChallengeNode plainRoles twoChallenges) := by
  rintro ⟨(_ | ⟨_, _ | ⟨_, tail⟩⟩), _⟩ ⟨(_ | ⟨_, _ | ⟨_, other⟩⟩), _⟩
  · exact isTrue rfl
  · exact isFalse (by intro h; cases h)
  · exact other.elim
  · exact isFalse (by intro h; cases h)
  · exact isTrue rfl
  · exact other.elim
  · exact tail.elim
  · exact tail.elim
  · exact tail.elim

private local instance (c : ChallengeNode plainRoles twoChallenges) :
    SampleableType (challengeSpec plainRoles twoChallenges c) :=
  match c with
  | ⟨.inl _, _⟩ => inferInstanceAs (SampleableType (Fin 4))
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => inferInstanceAs (SampleableType (Fin 4))
  | ⟨.inr ⟨_, .inr ⟨_, tail⟩⟩, _⟩ => tail.elim

private theorem drawTwo_eq_uniform :
    drawTwo = challengeQueryImpl plainRoles twoChallenges := by
  apply QueryImpl.ext
  rintro ⟨(_ | ⟨_, _ | ⟨_, tail⟩⟩), _⟩
  · rfl
  · rfl
  · exact tail.elim

private abbrev TwoSR := unifSpec + (counter + keyedChallengeSpec Bool twoChallenges)

private def secondChallenge : ChallengeNode plainRoles twoChallenges :=
  ⟨.inr ⟨(), .inl ⟨⟩⟩, rfl⟩

/-- A prover that queries the second challenge at input `false` and returns its answer
with the path left for completion. -/
private def querySecond : SRProver counter Bool twoChallenges (fun _ _ => Fin 4) := do
  let answer ← liftM (TwoSR.query (.inr (.inr (false, secondChallenge))))
  return ⟨false, ⟨(), (), ()⟩, answer⟩

private def twoCounts : TwoSR.Domain → Prop
  | .inr (.inr _) => True
  | _ => False

private instance : DecidablePred twoCounts
  | .inl _ | .inr (.inl _) => isFalse id
  | .inr (.inr _) => isTrue trivial

/-- The prover that queries the second challenge stays within a one-query budget. -/
private theorem querySecond_budget : IsQueryBoundP querySecond twoCounts 1 := by
  unfold querySecond
  rw [isQueryBoundP_query_bind_iff]
  refine ⟨Or.inr Nat.one_pos, fun u => ?_⟩
  apply isQueryBoundP_pure

private theorem two_srSoundness (init : ProbComp Nat) :
    twoVerifier.srSoundness (StatefulOracle.mk _ init tick) twoCounts
      boolRelation.language twoOutput.language
      1 (3 / 4) := by
  have hrbr := two_rbrSoundnessUsing
  rw [drawTwo_eq_uniform] at hrbr
  convert Verifier.srSoundness_of_rbrSoundness_uniform (world := ⟨_, init, tick⟩)
    (counts := twoCounts) (Q := 1) (k := 2) hrbr (fun _ => trivial)
    (fun _ => le_rfl) two_card using 1
  norm_num [div_eq_mul_inv]

/-- When the prover queries the second challenge first, the probability of accepting a
valid output for a false input is at most `3 / 4`. -/
example (init : ProbComp Nat) :
    (twoVerifier.srModel (StatefulOracle.mk _ init tick) twoCounts
        (Out := fun _ _ => Fin 4) 1).outcome
        ⟨querySecond, querySecond_budget⟩
        {(stmt, obs) : Bool × SROutcome counter Bool twoChallenges (fun _ _ => Fin 4)
          Nat | stmt ∉ boolRelation.language ∧
            ∃ t, obs.verdict = some t ∧ t ∈ twoOutput.language} ≤ 3 / 4 :=
  two_srSoundness init (fun _ _ => Fin 4) ⟨querySecond, querySecond_budget⟩

-- Disposition S1/S2: the path bound recovers arbitrary finite rank-indexed sums.
example {P : PFunctor.{1, 0}} {roles : PFunctor.Lens P rolePoly} {protocol : FreeM P PUnit}
    (rank : ChallengeNode roles protocol → ℕ) (error : ℕ → ℝ≥0∞) (count : ℕ)
    (hinj : ∀ path, Set.InjOn rank (challengeNodesOn roles protocol path))
    (hrange : ∀ path c, c ∈ challengeNodesOn roles protocol path → rank c < count) :
    ⨆ path : Path protocol, ∑ c ∈ challengeNodesOn roles protocol path, error (rank c) ≤
      ∑ j ∈ Finset.range count, error j := by
  simpa only [Nat.Ico_zero_eq_range] using
    iSup_sum_challengeNodesOn_le_rank_sum (fun c => error (rank c)) rank error 0 count
      hinj (fun path c hc => Finset.mem_Ico.mpr ⟨Nat.zero_le _, hrange path c hc⟩)
      (fun _ => le_rfl)

/-! ### Prefix-dependent challenge samplers -/

namespace AdaptiveChallenges

/-- Two erased Boolean challenges have one fixed path of the protocol spec. -/
abbrev protocolSpec : ProtocolSpec := .liftBind (.challenge Bool) (fun _ =>
  .liftBind (.challenge Bool) (fun _ => .pure ⟨⟩))

/-- The first challenge comes from the ambient service. -/
abbrev ambient : OracleSpec Unit := Unit →ₒ Bool

/-- The second challenge is the negation of the first, without changing the protocol spec. -/
def draws : PrefixChallengePrograms plainRoles ambient protocolSpec
  | _, _, .root _, _, _ => ambient.query ()
  | _, _, .down _ (.root _), _, history => pure (!history.1.val)
  | _, _, .down _ (.down _ tail), _, _ => nomatch tail

/-- A focal strategy that observes both challenges and returns a unit output. -/
def prover : ProverStrategy ambient protocolSpec (fun _ => Unit) :=
  pure (fun _ => pure (fun _ => pure ()))

/-- The actual executor retains the first challenge when choosing the second sampler. -/
theorem execution : runPrefixChallenges plainRoles protocolSpec prover draws =
    (do let x ← ambient.query ()
        pure ⟨⟨x, !x, ⟨⟩⟩, (), ⟨⟩⟩) := by
  rfl

/-- The ambient service answers with a uniform bit. -/
def uniformBit : QueryImpl ambient ProbComp where
  toFun _ := $ᵗ Bool

/-- Whether two challenges are equal. -/
def same (x y : Bool) : Bool := x == y

/-- Accept a true statement or two equal challenges. -/
def agree (stmt : Bool) (tr : Transcript protocolSpec) : Bool :=
  stmt || same tr.1 tr.2.1

/-- The state is true at a true statement, and at a leaf whose two challenges are equal. -/
def state : StateFunction plainRoles protocolSpec Bool {b | b = true}
    (fun stmt tr => agree stmt tr = true) where
  toFun {_} pathPrefix history stmt := match pathPrefix, history with
    | .root _, _ => stmt = true
    | .down _ (.root _), _ => stmt = true
    | .down _ (.down _ _), history => (stmt || same history.1.val history.2.1.val) = true
  emptyTranscript _ h := h
  proverMove pathPrefix _ _ h := by
    cases pathPrefix with
    | root => exact nomatch h
    | down _ tail =>
      cases tail with
      | root => exact nomatch h
      | down _ tail => cases tail
  fullTranscript pathPrefix history stmt h := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down _ tail =>
        cases tail
        rcases history with ⟨⟨x, _⟩, ⟨y, _⟩, ⟨⟩⟩
        exact h

/-- The adaptive experiment accepts the false statement with probability zero. The second
challenge always differs from the first. -/
theorem soundness :
    Pr{let y ← simulateQ uniformBit (runPrefixChallenges plainRoles protocolSpec prover draws >>=
      fun r => pure (agree false r.1))}[y = true] = 0 := by
  refine le_antisymm ((prEvent_runPrefixChallenges_soundness plainRoles state uniformBit
    (fun y : Bool => y = true) (fun _ => 0) draws (fun tr _ => pure (agree false tr)) false
    Bool.false_ne_true ?_ ?_ prover).trans (by simp)) zero_le
  · intro a next pathPrefix h history
    refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun x hx hflip => ?_)
    cases pathPrefix with
    | root => exact hflip.1 hflip.2
    | down b tail =>
      cases tail with
      | root =>
        rcases history with ⟨⟨y, _⟩, ⟨⟩⟩
        have hx' : x ∈ support (simulateQ uniformBit (pure (!y) : OracleComp ambient Bool)) := hx
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx'
        subst hx'
        cases y <;> exact Bool.false_ne_true hflip.2
      | down _ tail => cases tail
  · intro tr _ hpos
    by_contra hne
    simp [hne] at hpos

end AdaptiveChallenges

/-! ### A full-prefix draw reads oracle messages

The generic prefix runner passes each sender move, an oracle message included, to later draws.
Two executions whose prefixes have the same `viewRoles` projection can therefore receive different
challenges. An oracle-verifier API that exposes a prefix draw restricts it to the view.
-/

namespace OracleMessageDraw

/-- A Boolean oracle message, then a Boolean challenge. -/
abbrev protocolSpec : OracleProtocolSpec :=
  .liftBind (.oracle Bool OracleInterface.instDefault) fun _ =>
    .liftBind (.challenge Bool) fun _ => .pure ⟨⟩

/-- The draw makes no queries; the specification is only the draw's query interface. -/
abbrev spec : OracleSpec Unit := Unit →ₒ Bool

/-- The full-prefix draw sends the oracle bit as the challenge. -/
def copyOracle : PrefixChallengePrograms oracleRoles spec protocolSpec
  | _, _, .root _, h, _ => nomatch h
  | _, _, .down _ (.root _), _, history => pure history.1.val
  | _, _, .down _ (.down _ tail), _, _ => nomatch tail

/-- The prover sends the oracle bit `b`, then observes the challenge. -/
def prover (b : Bool) : OracleProverStrategy spec protocolSpec (fun _ => Unit) :=
  pure ⟨b, pure fun _ => pure ()⟩

/-- The generic run returns the oracle bit as the challenge. -/
theorem execution (b : Bool) :
    runPrefixChallenges oracleRoles protocolSpec (prover b) copyOracle =
      pure ⟨⟨b, b, ⟨⟩⟩, (), ⟨⟩⟩ :=
  rfl

/-- The verifier's view erases the oracle bit, so runs with the same challenge have equal views.
-/
theorem view_eq (x : Bool) :
    toView protocolSpec ⟨true, x, ⟨⟩⟩ = toView protocolSpec ⟨false, x, ⟨⟩⟩ :=
  rfl

end OracleMessageDraw

-- Disposition S4: models and their result types may vary with the authored prefix.
example {α : Type} (author : OptionT ProbComp α) {Result : α → Type}
    (sample : (a : α) → ProbComp (Result a)) (flip : (a : α) → Result a → Prop)
    (rank : α → ℕ) (error : ℕ → ℝ≥0∞) (round : ℕ)
    (hlocal : ∀ a, Pr{let r ← sample a}[flip a r] ≤ error (rank a))
    (hrank : ∀ a, rank a = round) :
    Pr{let escape ← (author >>= fun a => flip a <$> OptionT.lift (sample a))}[escape] ≤
      error round :=
  flip_random_model_le author sample flip (fun a => error (rank a)) hlocal
    (fun a => le_of_eq (congrArg error (hrank a)))

/-! ### A handler with missing probability mass -/

/-- Each ambient call succeeds with probability one half, independently of the challenge. -/
def optionalAmbient : QueryImpl counter (OptionT ProbComp) where
  toFun _ :=
    OptionT.mk do
      let b ← ($ᵗ Bool : ProbComp Bool)
      pure (if b then some 0 else none)

/-- Generic implication allows a target monad whose result universe is above its data. -/
example {m : Type → Type 1} [Monad m] [LawfulMonad m] [EvalDistSemantics m]
    [LawfulEvalDistSemantics m]
    {ι : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (H : QueryImpl (ambient + challengeSpec
      plainRoles protocol) m)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) (fresh : FreshChallenges H draw)
    (h : rbrSoundnessUsing plainRoles protocol inputLanguage
      (V.validAcceptanceWithHandler ⟨fun q => H (.inl q)⟩ outputLanguage)
        draw ε) :
    V.nonAdaptiveSoundnessWithHandler H inputLanguage outputLanguage (∑' c, ε c) :=
  Verifier.nonAdaptiveSoundnessWithHandler_of_rbrSoundnessUsing_tsum fresh h

/-- The optional handler keeps the challenge draw separate from ambient failure. -/
def optionalHandler : QueryImpl (counter + challengeSpec plainRoles coin) (OptionT ProbComp) :=
  QueryImpl.addLift optionalAmbient draw

/-- The optional challenge action has exactly the specified event marginals. -/
theorem optionalHandler_fresh : FreshChallenges optionalHandler draw := by
  intro c event
  simp only [optionalHandler, QueryImpl.addLift_def, QueryImpl.add_apply_inr,
    QueryImpl.liftTarget_apply, OptionT.prEvent_liftM]

/-- This verifier accepts a true input or a true challenge. Its prover may use the failing
ambient service even though its decision needs no ambient calls. -/
def optionalVerifier : Verifier counter coin Bool Nat where
  verify stmt view := OptionT.mk
    (pure (if (stmt || view.1) = true then some 0 else none))

/-- The optional verifier has the same acceptance condition as the counter verifier. -/
theorem optionalAcceptance (stmt : Bool) (tr : Transcript coin) :
    optionalVerifier.validAcceptanceWithHandler optionalAmbient anyOutput.language
      stmt tr ↔
      coinVerifier.validAcceptance tick stmt tr
        anyOutput.language := by
  classical
  rw [validAcceptance_iff mem_anyOutput]
  rcases tr with ⟨x, ⟨⟩⟩
  have key : simulateQ optionalAmbient (optionalVerifier.verify stmt
      ⟨x, ⟨⟩⟩).run =
        (pure (if (stmt || x) = true then some 0 else none) : OptionT ProbComp (Option Nat)) := rfl
  rw [Verifier.validAcceptanceWithHandler, Verifier.validAcceptanceWithRun, key, prEvent_pure]
  cases stmt <;> cases x <;>
    simp [anyOutput]

/-- The one-challenge certificate applies to the optional handler without a state encoding. -/
theorem optional_rbrSoundnessUsing :
    rbrSoundnessUsing plainRoles coin (boolRelation.language)
      (optionalVerifier.validAcceptanceWithHandler optionalAmbient anyOutput.language) draw
      (fun _ => 1 / 2) := by
  obtain ⟨F, hF⟩ := coin_rbrSoundnessUsing
  refine ⟨{
    toFun := F.toFun
    emptyTranscript := F.emptyTranscript
    proverMove := F.proverMove
    fullTranscript := ?_ }, hF⟩
  intro pathPrefix history stmt hfalse hacc
  exact F.fullTranscript pathPrefix history stmt hfalse ((optionalAcceptance _ _).mp hacc)

/-- Generic soundness applies in `OptionT ProbComp`, where ambient queries lose mass. -/
theorem optional_nonAdaptiveSoundness :
    optionalVerifier.nonAdaptiveSoundnessWithHandler optionalHandler
      boolRelation.language anyOutput.language (1 / 2) := by
  simpa only [one_nsmul] using
    Verifier.nonAdaptiveSoundnessWithHandler_of_rbrSoundnessUsing_uniform optionalHandler_fresh
      optional_rbrSoundnessUsing
      (fun _ => le_rfl) coin_card

/-- The actual optional run with a prover that reads the counter before and after the challenge:
the counter reads may fail, and the challenge is the uniform draw. -/
theorem optional_counting_run (stmt : Bool) :
    simulateQ optionalHandler (optionalVerifier.run stmt countingProver) = (do
      let _ ← optionalAmbient ()
      let b ← (OptionT.lift ($ᵗ Bool : ProbComp Bool) : OptionT ProbComp Bool)
      let n ← optionalAmbient ()
      pure ⟨⟨b, ⟨⟩⟩, n, if (stmt || b) = true then some 0 else none⟩ :
        OptionT ProbComp (Outcome plainRoles coin (fun _ => Nat) Nat)) := by
  rfl

/-- `optional_nonAdaptiveSoundness` bounds the acceptance probability of that run on a false
statement. -/
theorem optional_counting_bound :
    Pr{let ⟨_, _, decision⟩ ←
      (simulateQ optionalHandler (optionalVerifier.run false countingProver))}[
      ∃ t, decision = some t ∧ t ∈ anyOutput.language] ≤ 1 / 2 :=
  optional_nonAdaptiveSoundness (fun _ => Nat) false (fun hmem => by
    obtain ⟨_, h⟩ := (Set.mem_language_iff _ _).mp hmem
    exact Bool.false_ne_true h) countingProver

/-- The ambient handler really loses half its mass; this is not a lossless transformer test. -/
theorem optionalAmbient_mass : Pr{let _ ← optionalAmbient ()}[True] = 1 / 2 := by
  rw [OptionT.prEvent_eq_run]
  change Pr{let v ← (fun b => if b then some (0 : Nat) else none) <$>
    ($ᵗ Bool : ProbComp Bool)}[v.elim False (fun _ => True)] = 1 / 2
  rw [prEvent_map, prEvent_eq_evalDist_of_discrete]
  convert uniform_true using 1
  congr 1
  ext b
  cases b <;> simp

/-! ### Failure of the actual execution -/

namespace EmptyResponse

/-- An ambient service without any possible answer. -/
abbrev ambient : OracleSpec Unit := Unit →ₒ Empty

/-- Interpret every service request by failure. -/
def handler : QueryImpl ambient (OptionT ProbComp) where
  toFun _ := failure

/-- One public sender move. -/
def protocolSpec : ProtocolSpec := .liftBind (.message Unit) (fun _ => .pure ⟨⟩)

/-- The prover must obtain an impossible answer before sending. -/
def prover : ProverStrategy ambient protocolSpec (fun _ => Unit) := do
  let impossible ← liftM (ambient.query ())
  nomatch impossible

/-- A final decision that accepts every completed interaction. -/
def verifier : Verifier ambient protocolSpec Unit Unit where
  verify _ _ := pure ()

/-- The empty-response query fails before the prover can produce a move. -/
theorem interpreted_action : simulateQ handler prover =
    (failure : OptionT ProbComp ((_move : Unit) ×
      ProverStrategy ambient (.pure ⟨⟩) (fun _ => Unit))) := by
  simp [prover, handler, simulateQ_bind]

/-- There are no challenge nodes in the one-message protocol. -/
def noChallenges : QueryImpl (challengeSpec plainRoles protocolSpec) ProbComp where
  toFun c := by
    rcases c with ⟨node, h⟩
    rcases node with root | ⟨_, node⟩
    · cases h
    · nomatch node

/-- The actual verifier run has no returned outcome, including returned rejection. -/
theorem run_mass :
    Pr{let _ ← (simulateQ
      (handler.addLift noChallenges :
        QueryImpl (ambient + challengeSpec plainRoles protocolSpec) (OptionT ProbComp))
      (verifier.run () prover))}[True] = 0 := by
  have hfail : simulateQ
      (handler.addLift noChallenges :
        QueryImpl (ambient + challengeSpec plainRoles protocolSpec) (OptionT ProbComp))
      (verifier.run () prover) =
        (failure : OptionT ProbComp (Outcome plainRoles protocolSpec (fun _ => Unit)
          Unit)) := by
    rfl
  rw [hfail]
  simp

end EmptyResponse

end Interactive.ImplicationsTests

run_cmd do
  for name in [``Interactive.Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing,
      ``Interactive.Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_tsum,
      ``Interactive.Verifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform,
      ``Interactive.OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing,
      ``Interactive.OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_tsum,
      ``Interactive.OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform,
      ``Interactive.runPrefixChallenges_eq_run,
      ``Interactive.prEvent_runPrefixChallenges_le,
      ``Interactive.prEvent_runPrefixChallenges_soundness,
      ``Interactive.flip_random_model_le,
      ``Interactive.ImplicationsTests.AdaptiveChallenges.execution,
      ``Interactive.ImplicationsTests.AdaptiveChallenges.soundness,
      ``Interactive.ImplicationsTests.OracleMessageDraw.execution,
      ``Interactive.ImplicationsTests.OracleMessageDraw.view_eq,
      ``Interactive.ImplicationsTests.optional_counting_run,
      ``Interactive.ImplicationsTests.optional_counting_bound,
      ``Interactive.prEvent_run_le,
      ``Interactive.prEvent_run_state_le,
      ``Interactive.prEvent_run_state_le_of_local,
      ``Interactive.ReceiverPrefix.flip_le_of_encoded_marginals,
      ``Interactive.iSup_sum_challengeNodesOn_le_rank_sum,
      ``Interactive.Verifier.prEvent_run_le_of_local,
      ``Interactive.Verifier.prEvent_run_le_of_escape,
      ``Interactive.OracleVerifier.prEvent_run_le_of_escape,
      ``Interactive.Verifier.nonAdaptiveSoundnessWithRun_of_localSoundness,
      ``Interactive.Verifier.nonAdaptiveSoundness_iff_nonAdaptiveSoundnessWithRun,
      ``Interactive.Verifier.validAcceptance_iff_validAcceptanceWithRun,
      ``Interactive.Verifier.nonAdaptiveSoundnessWithHandler_of_rbrSoundnessUsing,
      ``Interactive.ImplicationsTests.optional_nonAdaptiveSoundness,
      ``Interactive.ImplicationsTests.optionalAmbient_mass,
      ``Interactive.ImplicationsTests.EmptyResponse.interpreted_action,
      ``Interactive.ImplicationsTests.EmptyResponse.run_mass,
      ``Interactive.StateFunction.escapeAlong,
      ``Interactive.flip_random_prefix_le,
      ``Interactive.flip_random_history_le,
      ``Interactive.ImplicationsTests.afterBit_node_ne,
      ``Interactive.ImplicationsTests.two_rbrSoundnessUsing] do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{name} depends on {ax}"
