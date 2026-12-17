/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Security.Composition.RoundByRoundKnowledge
import ArkLibTest.Interactive.Support

/-!
# Knowledge certificates with history-dependent challenges

Two Boolean challenges form a fixed protocol spec. The second challenge is the complement of the
first. The certificate has unit witnesses, identity backward maps and zero local errors, although
its leaf predicate compares both bits and its earlier predicates are false.
-/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens OracleComp
open MeasureTheory
open scoped ENNReal

namespace Interactive.PrefixKnowledgeTests

open Interaction

/-- Two Boolean challenges, with no public prover messages. -/
abbrev twoBits : ProtocolSpec :=
  .liftBind (.challenge Bool) fun _ => .liftBind (.challenge Bool) fun _ => .pure ⟨⟩

/-- The first bit is uniform; the second is the complement of the actual first bit. -/
def draw : PrefixDraw plainRoles ProbComp twoBits
  | _, _, .root _, _, _ => $ᵗ Bool
  | _, _, .down _ (.root _), _, history => pure (!history.1.val)

/-- Knowledge holds only at the full prefix at the leaf, when the two bits coincide. -/
def predicate : {t : FreeM PlainPoly PUnit} →
    (pathPrefix : Cursor.Spine twoBits t) → PartialTranscriptAt plainRoles pathPrefix → Prop
  | _, .root _, _ => False
  | _, .down _ (.root _), _ => False
  | _, .down _ (.down _ (.root _)), history => history.2.1.val = history.1.val

/-- Every backward map is the identity on unit witnesses. -/
def certificate : KnowledgeStateFunction plainRoles twoBits Unit
    (fun _ _ => Unit) (fun _ => Unit) (fun _ _ => False) (fun _ tr _ => tr.2.1 = tr.1) where
  Witness _ {_} _ _ := Unit
  toFun _ {_} pathPrefix history _ := predicate pathPrefix history
  extractRoot _ := some
  extractStep _ {_ _} _ _ _ := id
  extractLeaf _ _ _ := id
  emptyTranscript _ _ := False.elim
  proverMove pathPrefix _ _ ho := by
    cases pathPrefix with
    | root => cases ho
    | down _ tail =>
      cases tail with
      | root => cases ho
      | down _ tail => cases tail
  fullTranscript pathPrefix history _ _ h := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down _ tail =>
        cases tail
        exact h

/-- The full-prefix knowledge predicate certifies zero error at both receiver nodes. -/
theorem zero_error : rbrKnowledgeSoundnessPrefixDraw plainRoles twoBits
    (fun (_ _ : Unit) => False) (fun _ tr (_ : Unit) => tr.2.1 = tr.1)
    draw (fun _ _ _ => 0) := by
  refine ⟨certificate, ?_⟩
  intro stmt a next pathPrefix ho history
  cases pathPrefix with
  | root =>
    cases history
    rw [prefixSampleAt]
    change Pr{let x ← ($ᵗ Bool : ProbComp Bool)}[∃ _ : Unit, ¬ False ∧ False] ≤ 0
    simp
  | down _ tail =>
    cases tail with
    | root =>
      rcases history with ⟨⟨first, rfl⟩, history⟩
      cases history
      rw [prefixSampleAt]
      change Pr{let x ← (pure (!first) : ProbComp Bool)}[∃ _ : Unit, ¬ False ∧ x = first] ≤ 0
      cases first <;> simp
    | down _ tail => cases tail

/-- A one-challenge protocol used on either side of the seam. -/
abbrev oneBit : ProtocolSpec := .liftBind (.challenge Bool) fun _ => .pure ⟨⟩

/-- The suffix error may depend on the erased challenge in the first transcript. -/
def suffixError (tr : Transcript oneBit) : PrefixError plainRoles oneBit :=
  fun _ _ _ => cond (show Bool from tr.1) 2 3

-- Both prefix transcripts have the same path through the protocol spec, but the composed local
-- errors differ.
example : Generic.Transcript.path (roles := plainRoles) (s := oneBit) ⟨true, ⟨⟩⟩ =
    Generic.Transcript.path (roles := plainRoles) (s := oneBit) ⟨false, ⟨⟩⟩ := rfl

example (first : Bool) :
    combinePrefixDraw plainRoles oneBit (fun _ => oneBit) (fun _ _ _ => (1 : ℝ≥0∞)) suffixError
      (.down ⟨⟩ (.root _)) rfl ⟨⟨first, rfl⟩, ⟨⟩⟩ = cond first 2 3 := rfl

/-! ### Oracle verifier views

An oracle verifier's draw reads the verifier view of the history. The two executions below send
different oracle bits and have equal verifier views. A full-prefix draw can still return the bit.
-/

/-- An oracle bit followed by a challenge. -/
abbrev oracleThenBit : OracleProtocolSpec :=
  .liftBind (.oracle Bool OracleInterface.instDefault) fun _ =>
    .liftBind (.challenge Bool) fun _ => .pure ⟨⟩

-- Equal views: erasing the oracle bit `true` or `false` gives the same view history.
example : PartialTranscriptAt.mapMoves oracleRoles eraseOracle (protocol := oracleThenBit)
      (.down ⟨⟩ (.root _)) ⟨⟨true, rfl⟩, ⟨⟩⟩ =
    PartialTranscriptAt.mapMoves oracleRoles eraseOracle (protocol := oracleThenBit)
      (.down ⟨⟩ (.root _)) ⟨⟨false, rfl⟩, ⟨⟩⟩ := rfl

/-- A view-restricted draw draws the challenge the same way after either oracle bit. -/
theorem ofView_oracleBit_eq (d : PrefixDraw viewRoles ProbComp oracleThenBit) :
    PrefixDraw.ofView d (.down ⟨⟩ (.root _)) rfl ⟨⟨true, rfl⟩, ⟨⟩⟩ =
      PrefixDraw.ofView d (.down ⟨⟩ (.root _)) rfl ⟨⟨false, rfl⟩, ⟨⟩⟩ := rfl

/-- A full-prefix draw that returns the oracle bit as the challenge. -/
def leakyDraw : PrefixDraw oracleRoles ProbComp oracleThenBit := fun pathPrefix h history => by
  cases pathPrefix with
  | root => exact nomatch h
  | down _ tail =>
    cases tail with
    | root => exact (pure history.1.val : ProbComp Bool)
    | down _ tail => cases tail

-- The full-prefix draw separates the two executions.
example (b : Bool) : leakyDraw (.down ⟨⟩ (.root _)) rfl ⟨⟨b, rfl⟩, ⟨⟩⟩ = pure b := rfl

/-- A first stage that sends one oracle bit. -/
abbrev oracleBit : OracleProtocolSpec :=
  .liftBind (.oracle Bool OracleInterface.instDefault) fun _ => .pure ⟨⟩

/-- A second stage with one challenge. -/
abbrev challengeBit : OracleProtocolSpec := .liftBind (.challenge Bool) fun _ => .pure ⟨⟩

/-- The view combinator chooses the suffix draw from the first-stage view, so the suffix
challenge is drawn the same way after either first-stage oracle bit. -/
theorem combineView_oracleBit_eq (d₁ : PrefixDraw viewRoles ProbComp oracleBit)
    (d₂ : (view : ViewTranscript oracleBit) → PrefixDraw viewRoles ProbComp challengeBit) :
    PrefixDraw.ofView (combineViewPrefixDraw oracleBit (fun _ => challengeBit) d₁ d₂)
        (.down ⟨⟩ (.root _)) rfl ⟨⟨true, rfl⟩, ⟨⟩⟩ =
      PrefixDraw.ofView (combineViewPrefixDraw oracleBit (fun _ => challengeBit) d₁ d₂)
        (.down ⟨⟩ (.root _)) rfl ⟨⟨false, rfl⟩, ⟨⟩⟩ := rfl

/-- A suffix draw chosen from the full first transcript, which returns its oracle bit. -/
def leakySuffixDraw (tr₁ : OracleTranscript oracleBit) :
    PrefixDraw oracleRoles ProbComp challengeBit := fun pathPrefix _ _ => by
  cases pathPrefix with
  | root => exact (pure tr₁.1 : ProbComp Bool)
  | down _ tail => cases tail

-- The full-prefix combinator lets the first-stage oracle bit choose the suffix challenge.
example (d₁ : PrefixDraw viewRoles ProbComp oracleBit) (b : Bool) :
    combinePrefixDraw oracleRoles oracleBit (fun _ => challengeBit) (PrefixDraw.ofView d₁)
      leakySuffixDraw (.down ⟨⟩ (.root _)) rfl ⟨⟨b, rfl⟩, ⟨⟩⟩ = pure b := rfl

end Interactive.PrefixKnowledgeTests

run_cmd do
  for decl in [``Interactive.PrefixKnowledgeTests.zero_error,
      ``Interactive.appendPrefixSampler_eq_combinePrefixDraw,
      ``Interactive.combinePrefixDraw_ofNodes,
      ``Interactive.combinePrefixError_ofNodes,
      ``Interactive.rbrKnowledgeSoundnessPrefixDraw_append_prefix,
      ``Interactive.rbrKnowledgeSoundnessPrefixDraw_append_of_mid_prefix,
      ``Interactive.Verifier.rbrKnowledgeSoundnessPrefixDraw_append_prefix,
      ``Interactive.Verifier.rbrKnowledgeSoundnessPrefixDraw_append_of_pure_prefix,
      ``Interactive.PrefixDraw.ofView_ofNodesView,
      ``Interactive.ofView_combineViewPrefixDraw,
      ``Interactive.appendViewPrefixSampler_eq_combineViewPrefixDraw,
      ``Interactive.PrefixKnowledgeTests.ofView_oracleBit_eq,
      ``Interactive.PrefixKnowledgeTests.combineView_oracleBit_eq] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
