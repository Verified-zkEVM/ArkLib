/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Basic
public import ArkLib.Interactive.Security.Composition.RoundByRoundKnowledge

/-! # Oracle payloads and challenges as relation values -/

@[expose] public section

open PFunctor FreeM Interactive Interaction Oracle Interaction.TwoParty.Lens OracleComp
  MeasureTheory
open scoped ENNReal

namespace Interactive.WitnessContext.Examples.ExcludedIndices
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

/-- The prefix sends an oracle, draws a challenge and sends a public shape selector. -/
@[instance_reducible] def firstProtocol : OracleProtocol :=
  .liftBind (.oracle Nat OracleInterface.instDefault) fun _ =>
    .liftBind (.challenge Bool) fun _ =>
      .liftBind (.message Bool) fun _ => .pure ⟨⟩

/-- A public selector chooses a public unit message or a natural-number oracle message. -/
@[instance_reducible] def secondProtocol (choice : Bool) : OracleProtocol :=
  if choice then .liftBind (.message Unit) fun _ => .pure ⟨⟩
  else .liftBind (.oracle Nat OracleInterface.instDefault) fun _ => .pure ⟨⟩

/-- The number sent in a natural-number oracle message. -/
abbrev payload : Move oracleRoles (.oracle Nat OracleInterface.instDefault) → Nat := id

/-- A Boolean challenge. -/
abbrev bit : Move oracleRoles (.challenge Bool) → Bool := id

/-- The suffix shape depends only on the public prover selector. -/
abbrev suffix : Path firstProtocol → OracleProtocol := fun path => secondProtocol path.2.2.1

/-- The prefix protocol followed by the selected suffix. -/
abbrev combined : OracleProtocol := firstProtocol.append suffix

/-- The prefix verifier returns the challenge from its view and exports the sent oracle. -/
def firstVerifier : OracleVerifier OracleSpec.emptySpec firstProtocol
    Unit (fun _ => Bool) noInputs
    (fun _ => exportFamily) where
  decide _ _ v := pure (show Bool from v.val.2.1)
  outputMap _ path _ :=
    { f := fun x _ => x.2.1
      impl := ⟨fun q => liftM ((pathBundle noInputs firstProtocol path).spec.query (.inr
        (.inl q.2)))⟩
      law := fun _ _ => rfl }

/-- The suffix verifier accepts its input statement and passes the export through. -/
def secondVerifier (path : Path firstProtocol) : OracleVerifier
    OracleSpec.emptySpec (suffix path)
    Bool (fun _ => Bool)
    exportFamily
    (fun _ => exportFamily) where
  decide stmt _ _ := pure stmt
  outputMap _ _ _ := OracleMap.fst _ _

/-- The composite output map is the suffix output map after `suffixRoute`. -/
def compatible :
    OracleVerifier.OutputCompatibility firstVerifier secondVerifier where
  outputMap stmt path v :=
    ((secondVerifier (Path.split firstProtocol suffix path).1).outputMap false
      (Path.split firstProtocol suffix path).2
      (View.split firstProtocol suffix path v).2).comp
      (OracleVerifier.suffixRoute firstVerifier stmt path v)
  agrees _ _ _ _ _ _ := rfl

/-- The appended verifier. -/
def composed := firstVerifier.append secondVerifier compatible

/-- A completed prefix transcript. -/
abbrev firstPath (n : Nat) (b : Bool) (choice : Bool) :
    Transcript oracleRoles firstProtocol := ⟨n, b, choice, ⟨⟩⟩
/-- A completed suffix transcript at either public selector value. -/
def secondPath (choice : Bool) (m : Nat) : Transcript oracleRoles (secondProtocol choice) := by
  cases choice
  · exact ⟨m, ⟨⟩⟩
  · exact ⟨(), ⟨⟩⟩

/-- The composite exports the prefix oracle message on either selected suffix shape and either
challenge. -/
theorem composed_export_eq (n : Nat) (b choice : Bool) (m : Nat) :
    let tr := Transcript.append firstProtocol suffix
      (firstPath n b choice) (secondPath choice m)
    (composed.outputMap () tr.path (toView combined tr)).f
      (noData, oracleMessages combined tr) ⟨⟩ = n := by
  dsimp only
  cases choice <;> rfl

/-- The prefix draws `true`. -/
def firstDraw : QueryImpl (challengeSpec oracleRoles firstProtocol) ProbComp where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => (pure true : ProbComp Bool)
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- The suffix has no challenge. -/
def secondDraw (path : Path firstProtocol) :
    QueryImpl (challengeSpec oracleRoles (suffix path)) ProbComp := by
  rcases path with ⟨_, _, choice, ⟨⟩⟩
  cases choice
  all_goals
    exact ⟨fun c => match c with
      | ⟨.inl _, h⟩ => nomatch h
      | ⟨.inr ⟨_, n⟩, _⟩ => n.elim⟩

abbrev Stmt := Unit × (∀ i, NoData i)

/-- Ambient queries have no answer. -/
def impl : QueryImpl OracleSpec.emptySpec.{0, 0} (StateT Unit ProbComp) where
  toFun i := i.elim


/-- Different oracle payloads with the same challenge and public message have the same view. -/
theorem firstPath_same_view (n m : Nat) (b choice : Bool) :
    (firstPath n b choice).path = (firstPath m b choice).path ∧
      toView firstProtocol (firstPath n b choice) = toView firstProtocol (firstPath m b choice) :=
  ⟨rfl, rfl⟩

/-- The sent payload still distinguishes the full transcripts. -/
theorem firstPath_ne (n m : Nat) (h : n ≠ m) (b choice : Bool) :
    firstPath n b choice ≠ firstPath m b choice :=
  fun he => h (congrArg (fun tr : Transcript oracleRoles firstProtocol => payload tr.1) he)

private def withPathCarrier (_ : Path firstProtocol → Type) : Unit := ()
#check_failure withPathCarrier (fun tr : Transcript oracleRoles firstProtocol =>
  Fin (payload tr.1 + 1))

/-- The prefix checks the bound using the exported oracle. -/
def middle : IndexedRelation (Path firstProtocol) (fun _ => Bool × exportFamily.Data) :=
  ⟨fun _ => Nat, fun _ z j => z.1 = true ∧ j < z.2 () + 1⟩

/-- The suffix propagates the same oracle and bound. -/
def final : IndexedRelation (Path combined) (fun _ => Bool × exportFamily.Data) :=
  ⟨fun _ => Nat × Unit, fun _ z w => z.1 = true ∧ w.1 < z.2 () + 1⟩

/-- The relation tests the indicated claim and the exact bound in the exported data. -/
theorem middle_export_iff (n j : Nat) (b choice claim : Bool) :
    middle.rel (firstPath n b choice).path
      (claim, (firstVerifier.outputMap () _ (toView firstProtocol (firstPath n b choice))).f
        (noData, oracleMessages firstProtocol (firstPath n b choice))) j ↔
      claim = true ∧ j < Nat.succ n := Iff.rfl

/-- The prefix accepts the submitted number within the exported bound. -/
abbrev validMid (stmt : Stmt) (tr : Transcript oracleRoles firstProtocol) (j : Nat) :=
  firstVerifier.validAcceptance impl stmt tr {z | middle.rel tr.path z j}

/-- The appended verifier accepts the submitted number within the routed bound. -/
abbrev validFinal (stmt : Stmt) (tr : Transcript oracleRoles combined) (w : Nat × Unit) :=
  composed.validAcceptance impl stmt tr {z | final.rel tr.path z w}

private theorem validMid_iff (stmt : Stmt) (tr : Transcript oracleRoles firstProtocol) (j : Nat) :
    validMid stmt tr j ↔ bit tr.2.1 = true ∧ j < payload tr.1 + 1 := by
  rcases tr with ⟨n, b, choice, ⟨⟩⟩
  let : MeasurableSpace (Option Bool) := ⊤
  change (∃ _ : Unit, 0 < 𝒟[(pure (some b) : ProbComp (Option Bool))]
    {v | ∃ t, v = some t ∧ t = true ∧ j < Nat.succ n}) ↔ b = true ∧ j < Nat.succ n
  by_cases h : b = true <;> simp [h, Set.indicator_apply, apply_ite]

/-- The appended verifier uses the exported bound from the prefix. -/
theorem validFinal_iff (stmt : Stmt) (tr : Transcript oracleRoles combined)
    (w : Nat × Unit) :
    validFinal stmt tr w ↔ bit tr.2.1 = true ∧ w.1 < payload tr.1 + 1 := by
  rcases tr with ⟨n, b, choice, tr⟩
  cases choice <;> rcases tr with ⟨m, ⟨⟩⟩
  all_goals
    let : MeasurableSpace (Option Bool) := ⊤
    change (∃ _ : Unit, 0 < 𝒟[(pure (some b) : ProbComp (Option Bool))]
      {v | ∃ t, v = some t ∧ t = true ∧ w.1 < Nat.succ n}) ↔ b = true ∧ w.1 < Nat.succ n
    by_cases h : b = true <;> simp [h, Set.indicator_apply, apply_ite]

/-- The suffix input relation checks the challenge and the exported bound. -/
abbrev relMid (tr₁ : Transcript oracleRoles firstProtocol) (_ : Stmt) (j : Nat) : Prop :=
  bit tr₁.2.1 = true ∧ j < payload tr₁.1 + 1

/-- The prefix certificate carries the submitted number and tracks the challenge and bound. -/
def firstState : KnowledgeStateFunction oracleRoles firstProtocol Stmt (fun _ _ => Nat)
    (fun _ => Nat) (fun _ _ => False) validMid where
  Witness _ {_} _ _ := Nat
  toFun _ {_} pathPrefix history j := match pathPrefix, history with
    | .root _, _ => False
    | .down _ (.root _), _ => False
    | .down _ (.down _ _), history =>
        bit history.2.1.1 = true ∧ j < payload history.1.1 + 1
  extractRoot _ w := some w
  extractStep _ {_ _} _ _ _ w := w
  extractLeaf _ _ _ w := w
  emptyTranscript _ _ h := h.elim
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
  fullTranscript pathPrefix history stmt j h := by
    cases pathPrefix with
    | down _ tail =>
      cases tail with
      | down _ tail =>
        cases tail with
        | down _ tail =>
          cases tail
          rcases history with ⟨⟨n, rfl⟩, ⟨⟨b, rfl⟩, ⟨⟨choice, rfl⟩, ⟨⟩⟩⟩⟩
          exact (validMid_iff stmt ⟨n, b, choice, ⟨⟩⟩ j).1 h

/-- The suffix certificate extracts the number in its submitted witness. -/
def secondState (tr₁ : Transcript oracleRoles firstProtocol) :
    KnowledgeStateFunction oracleRoles (suffix tr₁.path) Stmt (fun _ _ => Nat × Unit)
      (fun _ => Nat) (relMid tr₁)
      (fun stmt tr₂ w => validFinal stmt (Transcript.append firstProtocol suffix tr₁ tr₂) w) := by
  rcases tr₁ with ⟨n, b, choice, ⟨⟩⟩
  cases choice
  all_goals
    refine {
      Witness := fun _ {_} _ _ => Nat
      toFun := fun _ {_} _ _ j => b = true ∧ j < Nat.succ n
      extractRoot := fun _ j => some j
      extractStep := fun _ {_ _} _ _ _ j => j
      extractLeaf := fun _ _ _ w => w.1
      emptyTranscript := fun _ j h => ⟨j, rfl, h⟩
      proverMove := fun _ _ _ _ _ _ h => h
      fullTranscript := ?_ }
    intro pathPrefix history stmt w h
    cases pathPrefix with
    | down _ tail =>
      cases tail
      rcases history with ⟨⟨m, rfl⟩, ⟨⟩⟩
      exact (validFinal_iff stmt _ w).1 h

/-- Every true suffix root state extracts a valid prefix witness. -/
theorem suffixRoot_extract_validMid (tr₁ : Transcript oracleRoles firstProtocol) (stmt : Stmt)
    (j : (secondState tr₁).Witness stmt (.root _) ⟨⟩)
    (h : (secondState tr₁).toFun stmt (.root _) ⟨⟩ j) :
    ∃ wit, (secondState tr₁).extractRoot stmt j = some wit ∧ validMid stmt tr₁ wit := by
  rcases tr₁ with ⟨n, b, choice, ⟨⟩⟩
  cases choice <;> exact ⟨j, rfl, (validMid_iff stmt _ j).2 h⟩

private theorem first_rbr :
    OracleVerifier.rbrKnowledgeSoundnessOfNodes firstVerifier impl (fun _ (_ : Nat) => False)
      (fun _ tr z j => middle.rel tr.path z j) firstDraw (fun _ => 1) :=
  ⟨firstState, fun _ a _ _ _ _ => by
    let : MeasurableSpace (Move oracleRoles a) := ⊤
    exact evalDist_apply_le_one _ _⟩

private theorem second_rbr (tr₁ : Transcript oracleRoles firstProtocol) :
    rbrKnowledgeSoundnessOfNodes oracleRoles (suffix tr₁.path) (relMid tr₁)
      (fun stmt tr₂ w => validFinal stmt (Transcript.append firstProtocol suffix tr₁ tr₂) w)
      (secondDraw tr₁.path) (fun _ => 1) :=
  ⟨secondState tr₁, fun _ a _ _ _ _ => by
    let : MeasurableSpace (Move oracleRoles a) := ⊤
    exact evalDist_apply_le_one _ _⟩

/-- Composition checks the same bound in the routed oracle with a view-based draw. -/
theorem composed_rbrKnowledgeSoundness_view :
    OracleVerifier.rbrKnowledgeSoundness composed impl (fun _ (_ : Nat) => False)
      (fun _ tr z w => final.rel tr.path z w)
      (combineViewPrefixDraw firstProtocol suffix (PrefixDraw.ofNodesView firstDraw)
        (fun path _ => PrefixDraw.ofNodesView (secondDraw path)))
      (combinePrefixDraw (m := fun _ => ℝ≥0∞) oracleRoles firstProtocol suffix
        (PrefixError.ofNodes oracleRoles fun _ => 1)
        (fun _ => PrefixError.ofNodes oracleRoles fun _ => 1)) :=
  rbrKnowledgeSoundness_append_view
    ((OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff ..).1 first_rbr)
    (fun tr₁ => by
      rw [PrefixDraw.ofView_ofNodesView]
      exact second_rbr tr₁)
    (fun tr₁ stmt j h => (validMid_iff stmt tr₁ j).2 h)

/-- An empty protocol used to check statement-indexed verifier composition. -/
abbrev indexedProtocol : Protocol := .pure ⟨⟩

/-- A verifier that returns its input natural-number statement. -/
def indexedVerifier : Verifier OracleSpec.emptySpec indexedProtocol Nat (fun _ => Nat) where
  decide n _ _ := pure n

/-- The empty protocol has no challenge. -/
def indexedDraw : QueryImpl (challengeSpec plainRoles indexedProtocol) ProbComp where
  toFun c := c.val.elim

/-- The middle and final relations check the accepted bound on a natural-number witness. -/
def bounded {C : Type} : IndexedRelation C (fun _ => Nat) :=
  ⟨fun _ => Nat, fun _ t j => j ≤ t⟩

private def indexedCertificate : KnowledgeStateFunction plainRoles indexedProtocol Nat
    (fun _ _ => Nat) (fun _ => Nat) (fun n w => w ≤ n)
    (fun n tr w => indexedVerifier.validAcceptance impl n tr {t | w ≤ t}) where
  Witness _ {_} _ _ := Nat
  toFun n {_} _ _ w := w ≤ n
  extractRoot _ w := some w
  extractStep _ {_ _} pathPrefix := nomatch pathPrefix
  extractLeaf _ _ _ w := w
  emptyTranscript _ w h := ⟨w, rfl, h⟩
  proverMove pathPrefix := nomatch pathPrefix
  fullTranscript pathPrefix history n w h := by
    cases pathPrefix
    rcases history with ⟨⟩
    obtain ⟨st, t, fin, hs, hw⟩ := (indexedVerifier.validAcceptance_iff_support ..).1 h
    change (some t, fin) ∈ support (pure (some n, st) : ProbComp _) at hs
    rw [support_pure, Set.mem_singleton_iff] at hs
    have ht := congrArg (fun z : Option Nat × Unit => z.1) hs
    exact (Option.some.inj ht) ▸ hw

private theorem indexed_standalone : Verifier.rbrKnowledgeSoundnessOfNodes indexedVerifier impl
    (fun n (w : Nat) => w ≤ n) (fun _ _ t w => w ≤ t) indexedDraw (fun _ => 0) :=
  ⟨indexedCertificate, fun _ _ _ pathPrefix => nomatch pathPrefix⟩

/-- A single Boolean challenge with no prover messages. -/
abbrev challengeProtocol : Protocol := .liftBind (.challenge Bool) fun _ => .pure ⟨⟩

/-- The middle claim after the challenge `c`: one after `true` and zero after `false`. -/
def bitClaim (c : Bool) : Nat := cond c 1 0

/-- A verifier that reads the challenge from its view and returns `bitClaim` of it. -/
def challengeVerifier :
    Verifier OracleSpec.emptySpec challengeProtocol Unit (fun _ => Nat) where
  decide _ _ v := pure (bitClaim v.1.1)

/-- The challenge is uniform. -/
def challengeDraw : QueryImpl (challengeSpec plainRoles challengeProtocol) ProbComp where
  toFun
  | ⟨.inl _, _⟩ => ($ᵗ Bool : ProbComp Bool)
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- Both challenges have the same public path and distinct transcript values. -/
theorem challenge_paths :
    let t₀ : Transcript plainRoles challengeProtocol := ⟨false, ()⟩
    let t₁ : Transcript plainRoles challengeProtocol := ⟨true, ()⟩
    t₀.path = t₁.path ∧ t₀ ≠ t₁ :=
  ⟨rfl, fun h => Bool.false_ne_true
    (congrArg (fun tr : Transcript plainRoles challengeProtocol => (tr.1 : Bool)) h)⟩

/-- The external witness is a natural number for either challenge. -/
def challengeCertificate : KnowledgeStateFunction plainRoles challengeProtocol Unit
    (fun _ _ => Nat) (fun _ => Unit) (fun _ _ => True)
    (fun stmt tr j => challengeVerifier.validAcceptance impl stmt tr {t | bounded.rel tr.path t j})
    where
  Witness _ {_} pathPrefix history := match pathPrefix, history with
    | .root _, _ => Unit
    | .down _ _, history => Fin (bitClaim history.1.1 + 1)
  toFun _ {_} _ _ _ := True
  extractRoot _ w := some w
  extractStep _ {_ _} pathPrefix _ _ _ := by
    cases pathPrefix with
    | root => exact ()
    | down _ tail => cases tail
  extractLeaf _ pathPrefix _ j := by
    cases pathPrefix with
    | down _ tail =>
      cases tail
      exact ⟨min j _, Nat.lt_succ_of_le (min_le_right ..)⟩
  emptyTranscript _ _ _ := ⟨_, rfl, trivial⟩
  proverMove _ _ _ _ _ _ _ := trivial
  fullTranscript _ _ _ _ _ := trivial

private theorem challenge_standalone :
    Verifier.rbrKnowledgeSoundnessOfNodes challengeVerifier impl
      (fun _ (_ : Unit) => True) (fun _ tr t j => bounded.rel tr.path t j)
      challengeDraw (fun _ => 0) :=
  ⟨challengeCertificate, fun _ a _ _ _ _ => by
    let : MeasurableSpace (Move plainRoles a) := ⊤
    simp [challengeCertificate]⟩

/-- The composed verifier checks the bound against the accepted claim with a fixed carrier. -/
theorem challenge_composed :
    Verifier.rbrKnowledgeSoundnessOfNodes
      (challengeVerifier.append (fun _ => indexedVerifier)) impl (fun _ (_ : Unit) => True)
      (fun _ tr t j => bounded.rel tr.path t j)
      ⟨combineDraw plainRoles challengeProtocol (fun _ => indexedProtocol) challengeDraw
        (fun _ => indexedDraw)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) plainRoles challengeProtocol
        (fun _ => indexedProtocol) (fun _ => 0) (fun _ _ => 0)) := by
  apply Verifier.rbrKnowledgeSoundness_append_of_pure challengeVerifier
    (fun _ => indexedVerifier) impl (fun _ tr => bitClaim tr.1) (fun _ _ => rfl)
    (fun _ _ j => j) (fun _ _ _ j => j) challenge_standalone (fun _ => indexed_standalone)
  · exact fun _ _ _ h => h
  · intro _ _ _ out original _ heq h
    have ht : out = original := eq_of_heq heq
    exact ht.symm ▸ h

end Interactive.WitnessContext.Examples.ExcludedIndices
