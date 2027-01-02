/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Quang Dao
-/

import ArkLib.Interactive.Security.SpecialSoundness.Composition
import ArkLib.Interactive.Choreo.SpecialSoundness
import ArkLib.Interactive.Choreo.Notation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Acceptance tests for the composition of special soundness

1. **A two-link composite.** The prover first sends a shift `d`, and then runs a Schnorr-style
   Σ-protocol for the statement `(g, h - d • g)`. The first link is special sound for the path
   shape with the extractor `w ↦ w + d`, and the Schnorr link is 2-special sound. The certificate
   of the composite comes from `specialSoundnessWithExtractor_append`, and the first link's
   certificate from `specialSoundnessWithExtractor_path_iff`.
2. **A loop of one round.** The oracle script `shiftStep` draws a challenge `r` and maps the claim
   `c` to `c + r`. Its extractor reads `r` from the tree and returns `w - r`. The extractor of the
   tail first checks that the leaf witness `w` is `c + r` for the claim `c` it receives, and
   returns `0` otherwise. The loop of one round followed by the tail `shiftStep` is special sound
   by `Choreo.specialSoundnessWithExtractor_repeatUp`, and its extractor `repeatUpTreeExtractor`
   of one round unfolds to `bindTreeExtractor` by `rfl`.
3. **Evaluation of composite extractors.** `#eval` runs the composite extractor of part 1 on a
   concrete tree over `ZMod 11`, and the loop extractor of part 2. The tail's check passes only
   at the claim `3 + 2` that the round's oracle verifier computes, so the result `3` shows that
   the tail receives that claim and not the input claim `3`.
4. **Breaks.** `#eval` shows that `TreeExtractor.withBreaks` returns a break that a leaf holds,
   returns the first of two breaks in the order of `TranscriptTree.leaves`, and runs the
   underlying extractor when no leaf holds one.
5. The new theorems use only the standard axioms.

Parts of this file were produced with Claude (Anthropic).
-/

open PFunctor FreeM Interactive Interactive.Choreo Interaction Interaction.TwoParty.Lens OracleComp
  OracleSpec
open scoped Interactive.Choreo.ProtocolNotation

namespace Interactive.SpecialSoundnessCompositionTests

/-! ### 1. A two-link composite -/

section TwoLinks

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- The spec of the first link: the prover sends a shift `d : F`. -/
abbrev shiftSpec (F : Type) : ProtocolSpec := ProtocolSpec.message F fun _ => ProtocolSpec.done

/-- The spec of a 3-move Σ-protocol: a first message `a : A`, a challenge `c : C` and a response
`z : Z`. -/
abbrev sigmaSpec (A C Z : Type) : ProtocolSpec :=
  ProtocolSpec.message A fun _ => ProtocolSpec.challenge C
    (ProtocolSpec.message Z fun _ => ProtocolSpec.done)

/-- The spec of the composite: the shift, then the Σ-protocol. -/
abbrev composedSpec (F G : Type) : ProtocolSpec :=
  (shiftSpec F).append fun _ => sigmaSpec G F F

/-- The Schnorr relation: the statement `(g, h)` and the witness `w` satisfy `h = w • g`. -/
def schnorrRelation (stmt : G × G) (w : F) : Prop :=
  stmt.2 = w • stmt.1

/-- The Schnorr check on the statement `(g, h)` and the transcript `(a, c, z)`:
`z • g = a + c • h`. -/
abbrev schnorrCheck (g h a : G) (c z : F) : Prop :=
  z • g = a + c • h

/-- The Schnorr verifier accepts a transcript `(a, c, z)` for the statement `(g, h)` when
`schnorrCheck g h a c z` holds. -/
def schnorrAccepts (stmt : G × G) (tr : Transcript (sigmaSpec G F F)) : Prop :=
  schnorrCheck (F := F) stmt.1 stmt.2 tr.1 tr.2.1 tr.2.2.1

/-- The statement of the Schnorr link after the shift `d`: `(g, h - d • g)`. -/
def shifted (stmt : G × G) (d : F) : G × G :=
  (stmt.1, stmt.2 - d • stmt.1)

/-- The composite accepts when the Schnorr link accepts the shifted statement. -/
def composedAccepts (stmt : G × G) (tr : Transcript (composedSpec F G)) : Prop :=
  schnorrAccepts (shifted (F := F) stmt tr.1) tr.2

/-- The Schnorr extractor: from the two challenges `c₀, c₁` and the responses `z₀, z₁` below the
first message, it returns `(z₀ - z₁) / (c₀ - c₁)`. -/
def schnorrExtractor :
    TreeExtractor plainRoles (sigmaSpec G F F) (TreeShape.threshold fun _ => 2) (G × G)
      (fun _ _ => Unit) (fun _ => F) :=
  fun _ tree =>
    let t := tree.child ⟨⟩
    let c : Fin 2 → F := fun j => t.moves j
    let z : Fin 2 → F := fun j => (t.child j).moves ⟨⟩
    (z 0 - z 1) / (c 0 - c 1)

/-- Two accepting Schnorr transcripts with a common first message and distinct challenges give
the witness `(z₁ - z₂) / (c₁ - c₂)`. -/
theorem schnorrRelation_of_accepts {g h a : G} {c₁ c₂ z₁ z₂ : F} (hne : c₁ ≠ c₂)
    (h₁ : z₁ • g = a + c₁ • h) (h₂ : z₂ • g = a + c₂ • h) :
    schnorrRelation (g, h) ((z₁ - z₂) / (c₁ - c₂)) := by
  have hsub : (z₁ - z₂) • g = (c₁ - c₂) • h := by
    rw [sub_smul, sub_smul, h₁, h₂, add_sub_add_left_eq_sub]
  change h = ((z₁ - z₂) / (c₁ - c₂)) • g
  rw [div_eq_inv_mul, mul_smul, hsub, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]

/-- **The Schnorr link is 2-special sound** with `schnorrExtractor`. -/
theorem schnorr_kSpecialSoundnessWithExtractor :
    kSpecialSoundnessWithExtractor plainRoles (fun _ => 2) schnorrRelation
      (fun stmt tr (_ : Unit) => schnorrAccepts stmt tr) (schnorrExtractor (F := F) (G := G)) := by
  rintro ⟨g, h⟩ tree hconf hacc
  have hinj : Function.Injective fun j : Fin 2 => ((tree.child ⟨⟩).moves j : F) :=
    ((TranscriptTree.conforms_challenge_iff _).mp
      ((TranscriptTree.conforms_message_iff tree).mp hconf)).1
  exact schnorrRelation_of_accepts (fun h01 => absurd (hinj h01) (by decide))
    (hacc ⟨⟩ (0 : Fin 2) ⟨⟩) (hacc ⟨⟩ (1 : Fin 2) ⟨⟩)

/-- The extractor of the first link: the path-shaped tree holds the shift `d` and, at its leaf, a
witness `w` for the shifted statement. It returns `w + d`. -/
def shiftExtractor :
    TreeExtractor plainRoles (shiftSpec F) TreeShape.path (G × G) (fun _ _ => F) (fun _ => F) :=
  fun _ tree =>
    let d : F := tree.moves ⟨⟩
    let w : F := tree.child ⟨⟩
    w + d

/-- **The first link is special sound** for the path shape: a witness for `(g, h - d • g)` plus
`d` is a witness for `(g, h)`. -/
theorem shift_specialSoundnessWithExtractor :
    specialSoundnessWithExtractor plainRoles TreeShape.path schnorrRelation
      (fun stmt (tr : Transcript (shiftSpec F)) w => schnorrRelation (shifted (F := F) stmt tr.1) w)
      (shiftExtractor (F := F) (G := G)) :=
  specialSoundnessWithExtractor_path_iff.mpr fun ⟨g, h⟩ ⟨d, ⟨⟩⟩ w hw => by
    change h - id (α := F) d • g = w • g at hw
    change h = (w + id (α := F) d) • g
    rw [add_smul, ← hw, sub_add_cancel]

/-- **The composite extractor**: `TreeExtractor.append` of the two extractors. The Schnorr
extractor runs below each shift, and the shift extractor runs on the tree of their outputs. -/
def composedExtractor :
    TreeExtractor plainRoles (composedSpec F G)
      (TreeShape.path.append fun _ => TreeShape.threshold fun _ => 2) (G × G)
      (fun _ _ => Unit) (fun _ => F) :=
  TreeExtractor.append (W := fun _ _ => Unit) shiftExtractor
    fun (tr₁ : Transcript (shiftSpec F)) stmt sub =>
    schnorrExtractor (shifted (F := F) stmt tr₁.1) sub

/-- **The composite is special sound**, by `specialSoundnessWithExtractor_append` from the
certificates of its two links. -/
theorem composed_specialSoundnessWithExtractor :
    specialSoundnessWithExtractor plainRoles
      (TreeShape.path.append fun _ => TreeShape.threshold fun _ => 2) schnorrRelation
      (fun stmt tr (_ : Unit) => composedAccepts stmt tr)
      (composedExtractor (F := F) (G := G)) :=
  specialSoundnessWithExtractor_append
    (relMid := fun (tr₁ : Transcript (shiftSpec F)) stmt w =>
      schnorrRelation (shifted (F := F) stmt tr₁.1) w)
    shift_specialSoundnessWithExtractor
    (fun (tr₁ : Transcript (shiftSpec F)) stmt sub hconf hacc =>
      schnorr_kSpecialSoundnessWithExtractor (shifted (F := F) stmt tr₁.1) sub hconf hacc)
    fun _ _ _ h => h

end TwoLinks

/-! ### 2. A loop of one round -/

section Loop

variable {F : Type} [CommRing F]

/-- The protocol of one round: one challenge in `F`. -/
abbrev roundSpec (F : Type) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge F OracleProtocolSpec.done

/-- One round: the verifier draws a challenge `r`, and the claim `c` becomes `c + r`. -/
def shiftStep : OracleScript F OracleBundle.empty F OracleBundle.empty
    (OracleProtocolSpec.challenge F OracleProtocolSpec.done) :=
  protocol
    input c, oracles M
    verifier sends challenge r : F
    output c + id (α := F) r, oracles M

/-- The relation at every boundary: the witness is the claim itself. -/
def claimRel : Set ((F × OracleBundle.empty.Data) × F) := {q | q.2 = q.1.1}

/-- The extractor of `shiftStep` for the path shape: it reads the challenge `r` and the leaf
witness `w` and returns `w - r`. -/
def shiftStepExtractor :
    TreeExtractor oracleRoles (OracleProtocolSpec.challenge F OracleProtocolSpec.done)
      TreeShape.path (F × OracleBundle.empty.Data) (fun _ _ => F) (fun _ => F) :=
  fun _ tree =>
    let r : F := tree.moves ⟨⟩
    let w : F := tree.child ⟨⟩
    w - r

/-- **`shiftStep` is special sound** for the path shape, from `claimRel` to `claimRel`. -/
theorem shiftStep_specialSoundnessWithExtractor :
    (oracleVerifier (shiftStep (F := F))).specialSoundnessWithExtractor TreeShape.path claimRel
      claimRel shiftStepExtractor :=
  specialSoundnessWithExtractor_path_iff.mpr fun ⟨c, M⟩ ⟨r, ⟨⟩⟩ w hw => by
    have hout := ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp hw).2
    change w = c + id (α := F) r at hout
    change w - id (α := F) r = c
    rw [hout, add_sub_cancel_right]

/-- The extractor of `shiftStep` that checks its claim: it reads the challenge `r` and the leaf
witness `w`, and returns `w - r` if `w = c + r` for the claim `c` of its statement, and `0`
otherwise. On a valid composite transcript, the check passes exactly when the tail receives the
claim computed by the preceding round. -/
def checkedShiftStepExtractor [DecidableEq F] :
    TreeExtractor oracleRoles (OracleProtocolSpec.challenge F OracleProtocolSpec.done)
      TreeShape.path (F × OracleBundle.empty.Data) (fun _ _ => F) (fun _ => F) :=
  fun stmt tree =>
    let r : F := tree.moves ⟨⟩
    let w : F := tree.child ⟨⟩
    if w = stmt.1 + r then w - r else 0

/-- **`shiftStep` is special sound with the checked extractor**: on a valid leaf the check
passes. -/
theorem shiftStep_checked_specialSoundnessWithExtractor [DecidableEq F] :
    (oracleVerifier (shiftStep (F := F))).specialSoundnessWithExtractor TreeShape.path claimRel
      claimRel checkedShiftStepExtractor :=
  specialSoundnessWithExtractor_path_iff.mpr fun ⟨c, M⟩ ⟨r, ⟨⟩⟩ w hw => by
    have hout := ((oracleVerifier_validAcceptance_iff _ _ _ _ _).mp hw).2
    change w = c + id (α := F) r at hout
    change (if w = c + id (α := F) r then w - id (α := F) r else 0) = c
    split_ifs
    rw [hout, add_sub_cancel_right]

/-- **A loop of one round is special sound**, by `Choreo.specialSoundnessWithExtractor_repeatUp`
from the certificates of the round and of the tail. -/
theorem repeatUp_one_specialSoundnessWithExtractor [DecidableEq F] :
    (oracleVerifier (repeatUp (T := fun _ => F) (B := fun _ => OracleBundle.empty)
      (W := fun _ => Unit) (p := fun _ => roundSpec F) 1 (fun _ => shiftStep)
        shiftStep)).specialSoundnessWithExtractor
      (repeatTreeShape (p := fun _ => roundSpec F) 1 (fun _ => TreeShape.path) TreeShape.path)
      claimRel claimRel
      (repeatUpTreeExtractor (T := fun _ => F) (B := fun _ => OracleBundle.empty)
        (W := fun _ => Unit) (p := fun _ => roundSpec F) (Wit := fun _ => F) 1
        (fun _ => shiftStep) (fun _ => shiftStepExtractor) checkedShiftStepExtractor) :=
  specialSoundnessWithExtractor_repeatUp (T := fun _ => F) (B := fun _ => OracleBundle.empty)
    (W := fun _ => Unit) (p := fun _ => roundSpec F) (Wit := fun _ => F) 1 (fun _ => shiftStep)
    shiftStep
    (fun _ => claimRel) (fun _ _ => TreeShape.hasLeaf_path) (fun _ => TreeShape.hasLeaf_path)
    (fun _ => shiftStep_specialSoundnessWithExtractor)
    shiftStep_checked_specialSoundnessWithExtractor

/-- The extractor of a loop of one round is `bindTreeExtractor` of the round and the tail. -/
example : repeatUpTreeExtractor (T := fun _ => F) (B := fun _ => OracleBundle.empty)
    (W := fun _ => Unit) (p := fun _ => roundSpec F) (Wit := fun _ => F) 1 (fun _ => shiftStep)
      (fun _ => shiftStepExtractor) shiftStepExtractor =
    bindTreeExtractor shiftStep shiftStepExtractor shiftStepExtractor :=
  rfl

end Loop

/-! ### 3. Evaluation of composite extractors -/

/-- `11` is prime, so `ZMod 11` is a field for the examples below. -/
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- A tree of the composite over `ZMod 11` for `g = 2` and `h = 3`. The prover sends the shift
`d = 4`, so the Schnorr link runs on `(2, 3 - 8) = (2, 6)`, whose witness is `3`: the first
message `10` with the accepting responses `8` to the challenge `1` and `6` to the challenge
`4`. -/
def composedSampleTree :
    TranscriptTree plainRoles (composedSpec (ZMod 11) (ZMod 11))
      (TreeShape.path.append fun _ => TreeShape.threshold fun _ => 2) fun _ => Unit :=
  TranscriptTree.node (fun _ => (4 : ZMod 11)) fun _ =>
    TranscriptTree.node (fun _ => (10 : ZMod 11)) fun _ =>
      TranscriptTree.node (fun j : Fin 2 => (![1, 4] j : ZMod 11)) fun j =>
        TranscriptTree.node (fun _ => (![8, 6] j : ZMod 11)) fun _ => ()

-- The composite accepts at both leaves.
/-- info: [true, true] -/
#guard_msgs in
#eval composedSampleTree.leaves.map fun l =>
  decide (schnorrCheck (F := ZMod 11) (G := ZMod 11) 2
    (shifted (F := ZMod 11) ((2 : ZMod 11), (3 : ZMod 11)) l.1.1).2 l.1.2.1 l.1.2.2.1 l.1.2.2.2.1)

-- The Schnorr extractor returns `3` below the shift, and the shift extractor adds `d = 4`, so the
-- composite extractor returns `7`; indeed `7 • 2 = 14 = 3` in `ZMod 11`.
/-- info: 7 -/
#guard_msgs in
#eval composedExtractor (F := ZMod 11) (G := ZMod 11) (2, 3) composedSampleTree

/-- A tree of the loop of one round over `ZMod 11`: the challenge `2` of the round, the challenge
`5` of the tail, and the final witness `10 = 3 + 2 + 5` at the leaf. -/
def loopSampleTree :
    TranscriptTree oracleRoles
      (repeatProtocolSpec (fun _ => roundSpec (ZMod 11)) 1 (roundSpec (ZMod 11)))
      (repeatTreeShape 1 (fun _ => TreeShape.path) TreeShape.path) fun _ => ZMod 11 :=
  TranscriptTree.node (fun _ => (2 : ZMod 11)) fun _ =>
    TranscriptTree.node (fun _ => (5 : ZMod 11)) fun _ => (10 : ZMod 11)

-- The tail's extractor runs at the claim `3 + 2` that the round's verifier computes. Its check
-- `10 = 5 + 5` passes and it returns `5`, and the round's extractor returns `5 - 2 = 3`. Had the
-- tail received the input claim `3`, its check `10 = 3 + 5` would fail, and the result would be
-- `0 - 2 = 9`.
/-- info: 3 -/
#guard_msgs in
#eval repeatUpTreeExtractor (T := fun _ => ZMod 11) (B := fun _ => OracleBundle.empty)
  (W := fun _ => Unit) (p := fun _ => roundSpec (ZMod 11)) (Wit := fun _ => ZMod 11) 1
  (fun _ => shiftStep)
  (fun _ => shiftStepExtractor) checkedShiftStepExtractor ((3 : ZMod 11), ()) loopSampleTree

/-- The tree of the tail alone: the challenge `5` and the leaf witness `10`. -/
def tailSampleTree :
    TranscriptTree oracleRoles (roundSpec (ZMod 11)) TreeShape.path fun _ => ZMod 11 :=
  TranscriptTree.node (fun _ => (5 : ZMod 11)) fun _ => (10 : ZMod 11)

-- The checked tail extractor at the claim `5` and at the input claim `3`: only the first passes
-- the check.
/-- info: (5, 0) -/
#guard_msgs in
#eval (checkedShiftStepExtractor ((5 : ZMod 11), ()) tailSampleTree,
  checkedShiftStepExtractor ((3 : ZMod 11), ()) tailSampleTree)

/-! ### 4. Breaks -/

/-- One Boolean challenge. -/
abbrev boolChallenge : ProtocolSpec := ProtocolSpec.challenge Bool ProtocolSpec.done

/-- An extractor that never returns a break: the sum of the leaf values. -/
def sumExtractor :
    TreeExtractor plainRoles boolChallenge (TreeShape.threshold fun _ => 2) Unit
      (fun _ _ => ℕ) (fun _ => ℕ ⊕ String) :=
  fun _ tree => .inl (tree.leaves.map (·.2)).sum

/-- A tree whose second leaf holds a break. -/
def treeWithBreak :
    TranscriptTree plainRoles boolChallenge (TreeShape.threshold fun _ => 2)
      fun _ => ℕ ⊕ String :=
  TranscriptTree.node (fun i : Fin 2 => ![false, true] i) fun i =>
    (![.inl 3, .inr "collision"] i : ℕ ⊕ String)

/-- A tree whose leaves hold witnesses only. -/
def treeWithoutBreak :
    TranscriptTree plainRoles boolChallenge (TreeShape.threshold fun _ => 2)
      fun _ => ℕ ⊕ String :=
  TranscriptTree.node (fun i : Fin 2 => ![false, true] i) fun i =>
    (![.inl 3, .inl 4] i : ℕ ⊕ String)

/-- A tree whose two leaves hold two different breaks. -/
def treeWithTwoBreaks :
    TranscriptTree plainRoles boolChallenge (TreeShape.threshold fun _ => 2)
      fun _ => ℕ ⊕ String :=
  TranscriptTree.node (fun i : Fin 2 => ![false, true] i) fun i =>
    (![.inr "first", .inr "second"] i : ℕ ⊕ String)

-- A break at a leaf is the result.
/-- info: Sum.inr "collision" -/
#guard_msgs in
#eval sumExtractor.withBreaks () treeWithBreak

-- Without breaks, the underlying extractor runs on the witnesses `3` and `4`.
/-- info: Sum.inl 7 -/
#guard_msgs in
#eval sumExtractor.withBreaks () treeWithoutBreak

-- With two breaks, the result is the first in the order of `leaves`.
/-- info: ([Sum.inr "first", Sum.inr "second"], Sum.inr "first") -/
#guard_msgs in
#eval (treeWithTwoBreaks.leaves.map fun l => (l.2 : ℕ ⊕ String),
  sumExtractor.withBreaks () treeWithTwoBreaks)

/-- `withBreaks` returns a break on the tree whose second leaf holds one. -/
example : sumExtractor.withBreaks.ReturnsBreak () treeWithBreak :=
  ⟨"collision", rfl⟩

/-! ### 5. Axioms -/

run_cmd do
  for decl in [``Interactive.specialSoundnessWithExtractor_append,
      ``Interactive.specialSoundnessWithExtractor_append_of_mid,
      ``Interactive.Verifier.specialSoundnessWithExtractor_append,
      ``Interactive.OracleVerifier.specialSoundnessWithExtractor_append,
      ``Interactive.specialSoundnessWithExtractor_iff_of_isEmpty_challengeNode,
      ``Interactive.specialSoundnessWithExtractor.withBreaks,
      ``Interactive.specialSoundnessWithExtractor_append_orBreak,
      ``Interactive.Verifier.specialSoundnessWithExtractor.withBreaks,
      ``Interactive.OracleVerifier.specialSoundnessWithExtractor.withBreaks,
      ``Interactive.Choreo.specialSoundnessWithExtractor_bindPath,
      ``Interactive.Choreo.specialSoundnessWithExtractor_bind,
      ``Interactive.Choreo.specialSoundnessWithExtractor_repeatUp,
      ``Interactive.Choreo.specialSoundnessWithExtractor_repeatDown,
      ``Interactive.SpecialSoundnessCompositionTests.composed_specialSoundnessWithExtractor,
      ``Interactive.SpecialSoundnessCompositionTests.repeatUp_one_specialSoundnessWithExtractor] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Interactive.SpecialSoundnessCompositionTests
