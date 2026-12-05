/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Adaptive

/-! # An adaptive prover chooses between two different protocol trees -/

@[expose] public section

namespace Interactive.WitnessContext.Examples.AdaptiveSize

open PFunctor FreeM Oracle OracleComp OracleSpec
open Adaptive

/-- The larger tree has an additional public message. -/
def tree : Bool → Protocol
  | false => .challenge Bool .done
  | true => .challenge Bool (.message Unit fun _ => .done)

/-- Each size admits two different input statements. -/
abbrev Statement (_ : Bool) := Bool

/-- The two witness carriers differ by a unit component. -/
def output : IndexedRelation (OutputIndex tree) (fun _ => Bool) where
  Witness
    | ⟨false, _⟩ => Bool
    | ⟨true, _⟩ => Bool × Unit
  rel
    | ⟨false, _⟩, b, w => b = w
    | ⟨true, _⟩, b, w => b = w.1

/-- The challenge at the root of each tree. -/
def root (size : Bool) : ChallengeNode plainRoles (tree size) := by
  cases size <;> exact ⟨.inl (), rfl⟩

instance (size : Bool) : Subsingleton (ChallengeNode plainRoles (tree size)) := by
  constructor
  cases size
  · rintro ⟨(_ | ⟨_, n⟩), _⟩ ⟨(_ | ⟨_, m⟩), _⟩
    · rfl
    · exact m.elim
    · exact n.elim
    · exact n.elim
  · have atRoot : ∀ q : ChallengeNode plainRoles (tree true), q = root true := by
      rintro ⟨(_ | ⟨_, (_ | ⟨_, n⟩)⟩), h⟩
      · rfl
      · cases h
      · exact n.elim
    exact fun a b => (atRoot a).trans (atRoot b).symm

/-- The cache compares both fields of the tagged input and the challenge node. -/
instance : DecidableEq (Key Statement tree) := fun a b =>
  if h : a.1 = b.1 then isTrue (by
    rcases a with ⟨a, n⟩
    rcases b with ⟨b, m⟩
    change a = b at h
    subst b
    exact congrArg (Sigma.mk a) (Subsingleton.elim n m))
  else isFalse (fun he => h (congrArg Sigma.fst he))

/-- Each keyed challenge samples a bit. -/
instance (k : Key Statement tree) : SampleableType (KeyAnswer Statement tree k) := by
  rcases k with ⟨⟨size, _⟩, q⟩
  rw [Subsingleton.elim q (root size)]
  cases size <;> exact inferInstanceAs (SampleableType Bool)

/-- The selected challenge cache, with an unused world slot and private coins. -/
abbrev World := unifSpec + (emptySpec + KeyAnswer Statement tree)

/-- Read the bit at the root of the selected tree. -/
def readRoot : (x : IndexedStmt Statement) → OracleComp World Bool
  | ⟨false, b⟩ => Adaptive.draw (ambient := emptySpec) Statement tree ⟨false, b⟩ (root false)
  | ⟨true, b⟩ => Adaptive.draw (ambient := emptySpec) Statement tree ⟨true, b⟩ (root true)

/-- Choose the small tree if its bit is true and the large tree otherwise. -/
def select (a b : Bool) : Submission Statement tree output :=
  if a then ⟨⟨false, false⟩, ⟨(), ()⟩, a⟩ else ⟨⟨true, false⟩, ⟨(), (), ()⟩, b, ()⟩

/-- Query both sizes before choosing an input. -/
def choose : OracleComp World (Submission Statement tree output) := do
  let a ← readRoot ⟨false, false⟩
  let b ← readRoot ⟨true, false⟩
  return select a b

/-- The two keys differ because their input contexts differ. -/
theorem different_sizes :
    (⟨⟨false, false⟩, root false⟩ : Key Statement tree) ≠ ⟨⟨true, false⟩, root true⟩ :=
  fun h => Bool.false_ne_true (congrArg (fun k : Key Statement tree => k.1.1) h)

/-- Distinct input values at one size have distinct keys. -/
theorem different_inputs :
    (⟨⟨false, false⟩, root false⟩ : Key Statement tree) ≠ ⟨⟨false, true⟩, root false⟩ :=
  fun h => Bool.false_ne_true (congrArg (fun k : Key Statement tree => k.1.2) h)

/-- Both queries count before the prover chooses its context. -/
theorem choose_bound_iff (Q : ℕ) :
    IsQueryBoundP choose (fun _ => True) Q ↔ 2 ≤ Q := by
  change ((¬ True ∨ 0 < Q) ∧
    ∀ _ : Bool, (¬ True ∨ 0 < Q - 1) ∧ ∀ _ : Bool, True) ↔ 2 ≤ Q
  simp
  omega

/-- The result carries a path at the size the chooser selected. -/
def chosenPath (z : Submission Statement tree output) : Path (tree z.1.1) := z.2.1

/-- The verifier returns the root challenge from the completed transcript. -/
def verifier (size : Bool) : Verifier emptySpec (tree size) Bool (fun _ => Bool) := by
  cases size <;> exact ⟨fun _ _ v => pure (show Bool from v.val.1)⟩

/-- Extraction reads the root again at the selected key. -/
def extract (x : IndexedStmt Statement) (_ : OutcomeAt Statement tree output
    (ambient := emptySpec) x) : OracleComp World (Option Bool) :=
  some <$> readRoot x

/-- The world shares a lazy cache across all stages. -/
abbrev cachedWorld : StatefulOracle unifSpec (emptySpec.{0, 0} + KeyAnswer Statement tree) :=
  (StatefulOracle.ofStateless ⟨fun q : PEmpty => q.elim⟩).prod (.cached (KeyAnswer Statement tree))

/-- The two-size experiment uses one cache for the prover, verifier and extractor. -/
def experiment :=
  cachedWorld.experiment
    (Adaptive.extractionGame Statement tree output verifier (WitIn := fun _ => Bool) extract choose)

/-- Store the two bits read before submitting the selected context. -/
def cache (a b : Bool) : (KeyAnswer Statement tree).QueryCache :=
  let initial : (KeyAnswer Statement tree).QueryCache := ∅
  let afterSmall := initial.cacheQuery ⟨⟨false, false⟩, root false⟩ a
  afterSmall.cacheQuery ⟨⟨true, false⟩, root true⟩ b

/-- After the two draws, the selected verdict and the extracted bit agree without another draw. -/
theorem extract_matches_verdict (a b : Bool) :
    (fun z => decide (z.2.2 = z.2.1.verdict)) <$>
      (simulateQ cachedWorld.withImports.impl
        (Adaptive.extractionGame Statement tree output verifier (WitIn := fun _ => Bool)
          extract (pure (select a b)))).run' (PUnit.unit, cache a b) =
      pure true := by
  cases a <;> cases b <;> rfl

end Interactive.WitnessContext.Examples.AdaptiveSize
