/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Quang Dao
-/

import ArkLib.Interactive.Security.SpecialSoundness.Basic
import ArkLib.Interactive.Choreo.Notation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Acceptance tests for transcript trees and special soundness

1. The tree type of a 3-move Σ-protocol with the threshold shape `2` is, by `rfl`, a first
   message, a family of two challenges indexed by `Fin 2`, and a response below each challenge.
2. A Schnorr-style Σ-protocol over a vector space is 2-special sound with the computable extractor
   `(z₀ - z₁) / (c₀ - c₁)`, which reads the two children of the challenge node by index. The
   statement holds both for the raw acceptance predicate and for the verifier of a `protocol`
   script. The same extractor, composed with `some`, is the `Option`-valued form of a fallible
   extractor.
3. A one-round protocol with a vector challenge in `F²` and the `star` shape is special sound. Its
   extractor reads the centre (index `none`) and, for each coordinate `u`, the neighbour
   `some ⟨u, 0⟩`. A star with two neighbours along coordinate `0` has three pairwise distinct
   challenges at that coordinate, which needs the distinctness of neighbours along a coordinate.
   A tree that repeats one of those neighbours does not conform.
4. `NodeShape.threshold_error_le` bounds the error of the threshold shape `2` over `ZMod 11` by
   `1 / 11`.
5. For the path shape, special soundness is extraction from one transcript
   (`specialSoundnessWithExtractor_path_iff`).
6. With Boolean challenges no tree has three distinct challenges, so every extractor satisfies
   3-special soundness for the empty relation: the shape is infeasible. With `k = 0` the tree with
   no children conforms.
7. The concrete Schnorr and star trees over `ZMod 11` conform to their shapes. `#eval` runs the
   Schnorr extractor, its `Option` form, the star extractor, `leaves` and `leafCount` on them,
   and the Schnorr verifier's check.

Parts of this file were produced with Claude (Anthropic).
-/

open PFunctor FreeM Interactive Interactive.Choreo Interaction Interaction.TwoParty.Lens OracleComp
  OracleSpec

namespace Interactive.SpecialSoundnessTests

/-! ### Σ-protocol trees -/

section SigmaProtocol

variable (A C Z : Type)

/-- The spec of a 3-move Σ-protocol: a first message `a : A`, a challenge `c : C` and a response
`z : Z`. -/
abbrev sigmaSpec : ProtocolSpec :=
  ProtocolSpec.message A fun _ => ProtocolSpec.challenge C
    (ProtocolSpec.message Z fun _ => ProtocolSpec.done)

/-- A Σ-protocol tree of the threshold shape `2` is a first message (one move, indexed by
`PUnit`), two challenges indexed by `Fin 2`, and one response below each challenge. -/
example (Leaf : Transcript (sigmaSpec A C Z) → Type) :
    TranscriptTree plainRoles (sigmaSpec A C Z) (TreeShape.threshold fun _ => 2) Leaf =
      ((a : PUnit.{1} → A) × ((i : PUnit.{1}) → (c : Fin 2 → C) × ((j : Fin 2) →
        (z : PUnit.{1} → Z) × ((l : PUnit.{1}) → Leaf ⟨a i, c j, z l, ⟨⟩⟩)))) :=
  rfl

end SigmaProtocol

/-! ### A Schnorr-style Σ-protocol -/

section Schnorr

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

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

/-- The Schnorr extractor. Below the first message, it reads the challenges `c₀` and `c₁` of the
children `0` and `1` of the challenge node, and the responses `z₀` and `z₁` below them, and
returns `(z₀ - z₁) / (c₀ - c₁)`. -/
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

/-- **The Schnorr protocol is 2-special sound** with the extractor `schnorrExtractor`: every tree
with two distinct challenges whose transcripts all accept gives a witness. -/
theorem schnorr_kSpecialSoundnessWithExtractor :
    kSpecialSoundnessWithExtractor plainRoles (fun _ => 2) schnorrRelation
      (fun stmt tr (_ : Unit) => schnorrAccepts stmt tr) (schnorrExtractor (F := F) (G := G)) := by
  rintro ⟨g, h⟩ tree hconf hacc
  have hinj : Function.Injective fun j : Fin 2 => ((tree.child ⟨⟩).moves j : F) :=
    ((TranscriptTree.conforms_challenge_iff _).mp
      ((TranscriptTree.conforms_message_iff tree).mp hconf)).1
  exact schnorrRelation_of_accepts (fun h01 => absurd (hinj h01) (by decide))
    (hacc ⟨⟩ (0 : Fin 2) ⟨⟩) (hacc ⟨⟩ (1 : Fin 2) ⟨⟩)

/-- **The `Option` form of the Schnorr extractor.** Composed with `some`, the extractor is
special sound for the lifted relation `fun stmt o => ∃ w, o = some w ∧ schnorrRelation stmt w`.
A fallible extractor has this witness type and this relation. -/
theorem schnorr_option_kSpecialSoundnessWithExtractor :
    kSpecialSoundnessWithExtractor plainRoles (fun _ => 2)
      (fun stmt (o : Option F) => ∃ w, o = some w ∧ schnorrRelation stmt w)
      (fun stmt tr (_ : Unit) => schnorrAccepts stmt tr)
      ((schnorrExtractor (F := F) (G := G)).mapInput fun _ => some) :=
  schnorr_kSpecialSoundnessWithExtractor.mapInput _ fun _ w hw => ⟨w, rfl, hw⟩

open scoped Interactive.Choreo.ProtocolNotation in
/-- The Schnorr protocol as a `protocol` script. The prover draws its nonce `r` from `nonce`,
sends `a = r • g`, keeps `(w, r)` as its state, and answers the challenge `c` with
`z = r + c * w`. The verifier does not depend on `nonce`. -/
def schnorrScript [DecidableEq G] (nonce : ProbComp F) :
    PlainScript (G × G) Unit (sigmaSpec G F F) F :=
  protocol
    input (g, h), witness w
    prover runs r ← nonce
    prover sends a : G := r • g, witness (w, r)
    verifier sends challenge c : F
    prover sends z : F := w.2 + c * w.1
    verifier checks "schnorr" : z • g = a + c • h
    output (), witness ()

/-- The check list of the Schnorr script's verifier on the transcript `(a, c, z)`: the single
check `"schnorr"`, which holds when `schnorrCheck g h a c z` does. -/
theorem schnorrScript_eval [DecidableEq G] (nonce : ProbComp F) (g h a : G) (c z : F) :
    ((schnorrScript nonce (g, h)).eval () ⟨a, c, z, ⟨⟩⟩).1 =
      [⟨"schnorr", decide (schnorrCheck g h a c z)⟩] :=
  rfl

/-- **The verifier of the Schnorr script is 2-special sound** with the extractor
`schnorrExtractor`, from the Schnorr relation to every output relation `outputRelation`. -/
theorem schnorrVerifier_specialSoundnessWithExtractor [DecidableEq G] (nonce : ProbComp F)
    (outputRelation : Set (Unit × Unit)) :
    (Choreo.verifier (schnorrScript (G := G) nonce)).specialSoundnessWithExtractor
      ⟨Unit, pure (), QueryImpl.empty⟩ (TreeShape.threshold fun _ => 2)
      {p | schnorrRelation p.1 p.2} outputRelation schnorrExtractor := by
  refine schnorr_kSpecialSoundnessWithExtractor.restrictOutput ?_
  rintro ⟨g, h⟩ ⟨a, c, z, ⟨⟩⟩ _ hacc
  obtain ⟨hchecks, _⟩ :=
    (Choreo.verifier_validAcceptance_iff (σ := Unit) _ QueryImpl.empty _ _ _).mp hacc
  rw [schnorrScript_eval] at hchecks
  have hcheck := of_decide_eq_true (hchecks _ List.mem_cons_self)
  exact hcheck

end Schnorr

/-! ### A star-shaped challenge -/

section Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- The star shape on a challenge in `F²`: a centre and, for each coordinate, one neighbour that
differs from the centre exactly at that coordinate. -/
abbrev starNode : NodeShape (Fin 2 → F) :=
  NodeShape.star (fun _ : Fin 2 => F) fun _ => 2

/-- The neighbour of the centre at the coordinate `u`. -/
def starNeighbour (u : Fin 2) : (starNode (F := F)).Index :=
  some ⟨u, ⟨0, Nat.one_pos⟩⟩

/-- The tree shape of a Σ-protocol with a challenge in `F²` and the star shape at the
challenge. -/
abbrev starShape : TreeShape plainRoles (sigmaSpec G (Fin 2 → F) F) :=
  TreeShape.message fun _ => TreeShape.challenge starNode
    (TreeShape.message fun _ => TreeShape.done)

/-- The relation of two discrete logarithms with a common base: the statement `(g, h)` and the
witness `w` satisfy `h u = w u • g` for both coordinates `u`. -/
def starRelation (stmt : G × (Fin 2 → G)) (w : Fin 2 → F) : Prop :=
  ∀ u, stmt.2 u = w u • stmt.1

/-- The check of a Schnorr protocol for two discrete logarithms, with the challenge `c ∈ F²`:
`z • g = a + ∑ u, c u • h u`. -/
abbrev starCheck (g : G) (h : Fin 2 → G) (a : G) (c : Fin 2 → F) (z : F) : Prop :=
  z • g = a + ∑ u, c u • h u

/-- The verifier accepts a transcript `(a, c, z)` for the statement `(g, h)` when
`starCheck g h a c z` holds. -/
def starAccepts (stmt : G × (Fin 2 → G)) (tr : Transcript (sigmaSpec G (Fin 2 → F) F)) : Prop :=
  starCheck (F := F) stmt.1 stmt.2 tr.1 tr.2.1 tr.2.2.1

/-- The star extractor. At the coordinate `u`, it reads the centre's challenge and response and
those of the neighbour at `u`, and divides the difference of the responses by the difference of
the challenges at `u`. -/
def starExtractor :
    TreeExtractor plainRoles (sigmaSpec G (Fin 2 → F) F) starShape (G × (Fin 2 → G))
      (fun _ _ => Unit) (fun _ => Fin 2 → F) :=
  fun _ tree u =>
    let t := tree.child ⟨⟩
    let c : Fin 2 → F := t.moves none
    let c' : Fin 2 → F := t.moves (starNeighbour u)
    let z : F := (t.child none).moves ⟨⟩
    let z' : F := (t.child (starNeighbour u)).moves ⟨⟩
    (z - z') / (c u - c' u)

/-- Two accepting transcripts with a common first message whose challenges differ exactly at the
coordinate `u` give the discrete logarithm of `h u`. -/
theorem starRelation_coord {g a : G} {h : Fin 2 → G} {c₀ c₁ : Fin 2 → F} {z₀ z₁ : F} (u : Fin 2)
    (hne : c₁ u ≠ c₀ u) (hagree : ∀ v, v ≠ u → c₁ v = c₀ v)
    (h₀ : z₀ • g = a + ∑ v, c₀ v • h v) (h₁ : z₁ • g = a + ∑ v, c₁ v • h v) :
    schnorrRelation (g, h u) ((z₀ - z₁) / (c₀ u - c₁ u)) := by
  have hsplit : ∀ c : Fin 2 → F,
      ∑ v, c v • h v = c u • h u + ∑ v ∈ Finset.univ.erase u, c v • h v :=
    fun c => (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
  have hrest : ∑ v ∈ Finset.univ.erase u, c₁ v • h v = ∑ v ∈ Finset.univ.erase u, c₀ v • h v :=
    Finset.sum_congr rfl fun v hv => by rw [hagree v (Finset.ne_of_mem_erase hv)]
  refine schnorrRelation_of_accepts (a := a + ∑ v ∈ Finset.univ.erase u, c₀ v • h v) hne.symm
    ?_ ?_
  · rw [h₀, hsplit]
    abel
  · rw [h₁, hsplit, hrest]
    abel

/-- **The star protocol is special sound** with the extractor `starExtractor`: every tree of the
star shape whose transcripts all accept gives both discrete logarithms. -/
theorem star_specialSoundnessWithExtractor :
    specialSoundnessWithExtractor plainRoles starShape starRelation
      (fun stmt tr (_ : Unit) => starAccepts stmt tr) (starExtractor (F := F) (G := G)) := by
  rintro ⟨g, h⟩ tree hconf hacc u
  have hgood := ((TranscriptTree.conforms_challenge_iff _).mp
    ((TranscriptTree.conforms_message_iff tree).mp hconf)).1
  obtain ⟨hne, hagree⟩ := hgood.1 u ⟨0, Nat.one_pos⟩
  exact starRelation_coord (c₀ := (tree.child ⟨⟩).moves none)
    (c₁ := (tree.child ⟨⟩).moves (starNeighbour u)) u hne hagree
    (hacc ⟨⟩ none ⟨⟩) (hacc ⟨⟩ (starNeighbour u) ⟨⟩)

end Star

/-! ### The error of the threshold shape -/

/-- Under the uniform draw from `ZMod 11`, the threshold shape `2` has error at most `1 / 11`: a
set without two distinct challenges has at most one element. -/
example : (NodeShape.threshold (ZMod 11) 2).error ($ᵗ ZMod 11) ≤ 1 / 11 := by
  simpa [ZMod.card] using NodeShape.threshold_error_le (C := ZMod 11) 2

/-! ### The path shape -/

/-- One prover message, a natural number, and nothing else. -/
abbrev sendNat : ProtocolSpec := ProtocolSpec.message ℕ fun _ => ProtocolSpec.done

/-- The check that `x` is a square root of `n`. -/
abbrev squareCheck (n x : ℕ) : Prop := x * x = n

/-- The extractor of the path shape that returns the prover's message. -/
def sendNatExtractor :
    TreeExtractor plainRoles sendNat TreeShape.path ℕ (fun _ _ => Unit) (fun _ => ℕ) :=
  fun _ tree => tree.moves ⟨⟩

/-- **Extraction from one transcript.** A prover who sends a square root of the statement reveals
it, so the extractor that reads the message is special sound for the path shape. -/
example : specialSoundnessWithExtractor plainRoles TreeShape.path squareCheck
    (fun n (tr : Transcript sendNat) (_ : Unit) => squareCheck n tr.1) sendNatExtractor :=
  specialSoundnessWithExtractor_path_iff.mpr fun _ _ _ h => h

/-! ### Degenerate shapes -/

/-- One Boolean challenge. -/
abbrev boolChallenge : ProtocolSpec := ProtocolSpec.challenge Bool ProtocolSpec.done

/-- **An infeasible shape.** No tree of `boolChallenge` has three distinct challenges, so the
constant extractor satisfies 3-special soundness for the empty relation. -/
theorem boolChallenge_three_kSpecialSoundnessWithExtractor :
    kSpecialSoundnessWithExtractor plainRoles (protocol := boolChallenge) (StmtIn := Unit)
      (W := fun _ _ => Unit) (WitIn := fun _ => Unit) (fun _ => 3) (fun _ _ => False)
      (fun _ _ _ => True) (fun _ _ => ()) := by
  refine specialSoundnessWithExtractor_of_forall_not_conforms fun _ tree hconf => ?_
  have hinj : Function.Injective (α := Fin 3) (β := Bool) fun i => tree.moves i :=
    ((TranscriptTree.conforms_challenge_iff tree).mp hconf).1
  have hcard := Fintype.card_le_of_injective _ hinj
  simp at hcard

/-- The tree of `boolChallenge` with no children, for the threshold shape `0`. -/
def emptyBoolTree :
    TranscriptTree plainRoles boolChallenge (TreeShape.threshold fun _ => 0) fun _ => Unit :=
  TranscriptTree.node (fun i : Fin 0 => Fin.elim0 i) fun i => Fin.elim0 i

/-- **An empty family of children.** With `k = 0` the tree with no children conforms. -/
example : emptyBoolTree.Conforms :=
  (TranscriptTree.conforms_challenge_iff _).mpr ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- info: 0 -/
#guard_msgs in
#eval emptyBoolTree.leafCount

/-! ### Evaluation -/

/-- `11` is prime, so `ZMod 11` is a field for the examples below. -/
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- A Schnorr tree over `ZMod 11` for `g = 2` and the witness `3`, so `h = 6`: the first message
`10` with the accepting responses `8` to the challenge `1` and `6` to the challenge `4`. -/
def schnorrSampleTree :
    TranscriptTree plainRoles (sigmaSpec (ZMod 11) (ZMod 11) (ZMod 11))
      (TreeShape.threshold fun _ => 2) fun _ => Unit :=
  TranscriptTree.node (fun _ => (10 : ZMod 11)) fun _ =>
    TranscriptTree.node (fun j : Fin 2 => (![1, 4] j : ZMod 11)) fun j =>
      TranscriptTree.node (fun _ => (![8, 6] j : ZMod 11)) fun _ => ()

/-- The Schnorr sample tree has two distinct challenges, so it conforms to the threshold shape. -/
example : schnorrSampleTree.Conforms :=
  (TranscriptTree.conforms_message_iff _).mpr <| (TranscriptTree.conforms_challenge_iff _).mpr
    ⟨show Function.Injective fun j : Fin 2 => (![1, 4] j : ZMod 11) by decide,
      fun _ => (TranscriptTree.conforms_message_iff _).mpr trivial⟩

-- The extractor recovers the witness `(8 - 6) / (1 - 4) = 3`.
/-- info: 3 -/
#guard_msgs in
#eval schnorrExtractor (F := ZMod 11) (G := ZMod 11) (2, 6) schnorrSampleTree

-- The `Option` form of the extractor.
/-- info: some 3 -/
#guard_msgs in
#eval (schnorrExtractor (F := ZMod 11) (G := ZMod 11)).mapInput (fun _ => some) (2, 6)
  schnorrSampleTree

-- The challenges and responses at the leaves, in index order, and the number of leaves.
/-- info: ([(1, 8), (4, 6)], 2) -/
#guard_msgs in
#eval (schnorrSampleTree.leaves.map fun l =>
  (id (α := ZMod 11) l.1.2.1, id (α := ZMod 11) l.1.2.2.1), schnorrSampleTree.leafCount)

-- The Schnorr check holds at both leaves.
/-- info: [true, true] -/
#guard_msgs in
#eval schnorrSampleTree.leaves.map fun l =>
  decide (schnorrCheck (F := ZMod 11) (G := ZMod 11) 2 6 l.1.1 l.1.2.1 l.1.2.2.1)

-- The verifier's check holds on both transcripts of the tree and fails on a tampered response.
/-- info: [true, true, false] -/
#guard_msgs in
#eval ([(1, 8), (4, 6), (4, 7)] : List (ZMod 11 × ZMod 11)).map fun cz =>
  ((schnorrScript (F := ZMod 11) (G := ZMod 11) (pure 0) (2, 6)).eval ()
    ⟨(10 : ZMod 11), cz.1, cz.2, ⟨⟩⟩).1.all (·.holds)

/-- The challenges of the sample star tree: the centre `(1, 1)` and, at the coordinate `u`, the
neighbour that changes coordinate `u` to `2`. -/
def starSampleChallenges (i : (starNode (F := ZMod 11)).Index) : Fin 2 → ZMod 11 :=
  Option.elim i ![1, 1] fun p => Function.update ![1, 1] p.1 2

/-- The responses of the sample star tree for the nonce `1` and the witness `(3, 5)`:
`z = 1 + 3 c₀ + 5 c₁`. -/
def starSampleResponses (i : (starNode (F := ZMod 11)).Index) : ZMod 11 :=
  Option.elim i 9 fun p => ![1, 3] p.1

/-- A star tree over `ZMod 11` for `g = 2` and the witness `(3, 5)`, so `h = (6, 10)`: the first
message `2 = 1 • g` with the centre and both neighbours. -/
def starSampleTree :
    TranscriptTree plainRoles (sigmaSpec (ZMod 11) (Fin 2 → ZMod 11) (ZMod 11))
      (starShape (F := ZMod 11)) fun _ => Unit :=
  TranscriptTree.node (fun _ => (2 : ZMod 11)) fun _ =>
    TranscriptTree.node starSampleChallenges fun i =>
      TranscriptTree.node (fun _ => starSampleResponses i) fun _ => ()

/-- The star sample tree has the star shape: each neighbour changes only its own coordinate. -/
example : starSampleTree.Conforms :=
  (TranscriptTree.conforms_message_iff _).mpr <| (TranscriptTree.conforms_challenge_iff _).mpr
    ⟨show (starNode (F := ZMod 11)).good starSampleChallenges by
        dsimp only [starNode, NodeShape.star]
        decide,
      fun _ => (TranscriptTree.conforms_message_iff _).mpr trivial⟩

-- The star tree has `1 + 2` leaves, and every transcript passes the check.
/-- info: (3, [true, true, true]) -/
#guard_msgs in
#eval (starSampleTree.leafCount, starSampleTree.leaves.map fun l =>
  decide (starCheck (F := ZMod 11) (G := ZMod 11) 2 ![6, 10] l.1.1 l.1.2.1 l.1.2.2.1))

-- The extractor recovers the witness `(3, 5)`.
/-- info: [3, 5] -/
#guard_msgs in
#eval List.ofFn (starExtractor (F := ZMod 11) (G := ZMod 11) (2, ![6, 10]) starSampleTree)

/-! ### Several neighbours along one coordinate -/

section StarThree

variable {A : Type}

/-- The star shape on `A²` with the threshold `3` at coordinate `0` and `2` at coordinate `1`: a
centre, two neighbours along coordinate `0` and one along coordinate `1`. -/
abbrev star3Node (A : Type) : NodeShape (Fin 2 → A) :=
  NodeShape.star (fun _ : Fin 2 => A) ![3, 2]

/-- The first neighbour along coordinate `0`. -/
def star3First : (star3Node A).Index := some ⟨0, ⟨0, by decide⟩⟩

/-- The second neighbour along coordinate `0`. -/
def star3Second : (star3Node A).Index := some ⟨0, ⟨1, by decide⟩⟩

/-- **A good family of `star3Node` has three pairwise distinct challenges at coordinate `0`**:
the centre's and those of the two neighbours along coordinate `0`. The two neighbours differ by
the distinctness of neighbours along a coordinate. -/
theorem star3_pairwise_distinct {c : (star3Node A).Index → Fin 2 → A}
    (hc : (star3Node A).good c) :
    c star3First 0 ≠ c none 0 ∧ c star3Second 0 ≠ c none 0 ∧
      c star3First 0 ≠ c star3Second 0 :=
  ⟨(hc.1 0 ⟨0, by decide⟩).1, (hc.1 0 ⟨1, by decide⟩).1,
    (hc.2 0).ne (show (⟨0, by decide⟩ : Fin (![3, 2] 0 - 1)) ≠ ⟨1, by decide⟩ by decide)⟩

/-- The tree shape of a protocol with one challenge in `A²` between two empty messages, with the
shape `star3Node` at the challenge. -/
abbrev star3Shape : TreeShape plainRoles (sigmaSpec Unit (Fin 2 → A) Unit) :=
  TreeShape.message fun _ => TreeShape.challenge (star3Node A)
    (TreeShape.message fun _ => TreeShape.done)

/-- The tree of the protocol of `star3Shape` with the challenges `c` at the challenge node. -/
def star3Tree (c : (star3Node A).Index → Fin 2 → A) :
    TranscriptTree plainRoles (sigmaSpec Unit (Fin 2 → A) Unit) star3Shape fun _ => Unit :=
  TranscriptTree.node (fun _ => ()) fun _ =>
    TranscriptTree.node c fun _ => TranscriptTree.node (fun _ => ()) fun _ => ()

/-- `star3Tree c` conforms exactly when `c` is a good family for `star3Node`. -/
theorem conforms_star3Tree_iff (c : (star3Node A).Index → Fin 2 → A) :
    (star3Tree c).Conforms ↔ (star3Node A).good c :=
  ((TranscriptTree.conforms_message_iff _).trans (TranscriptTree.conforms_challenge_iff _)).trans
    ⟨fun h => h.1, fun h => ⟨h, fun _ => (TranscriptTree.conforms_message_iff _).mpr trivial⟩⟩

end StarThree

/-- Challenges in `(ZMod 11)²` with the centre `(1, 1)`, the values `2` and `3` at coordinate `0`
for the two neighbours along it, and the value `2` at coordinate `1` for the neighbour along it. -/
def star3Challenges (i : (star3Node (ZMod 11)).Index) : Fin 2 → ZMod 11 :=
  Option.elim i ![1, 1] fun p => Function.update ![1, 1] p.1 (if p.2.val = 0 then 2 else 3)

/-- The challenges of `star3Challenges`, except that both neighbours along coordinate `0` take the
value `2` there. -/
def star3RepeatedChallenges (i : (star3Node (ZMod 11)).Index) : Fin 2 → ZMod 11 :=
  Option.elim i ![1, 1] fun p => Function.update ![1, 1] p.1 2

/-- The tree with two distinct neighbours along coordinate `0` conforms. -/
example : (star3Tree star3Challenges).Conforms := by
  rw [conforms_star3Tree_iff]
  dsimp only [star3Node, NodeShape.star]
  decide

/-- **The tree that repeats a neighbour along coordinate `0` does not conform.** Its two neighbours
along coordinate `0` have the same challenge value there. -/
example : ¬ (star3Tree star3RepeatedChallenges).Conforms := fun h =>
  (star3_pairwise_distinct ((conforms_star3Tree_iff _).mp h)).2.2 (by decide)

/-- info: 4 -/
#guard_msgs in
#eval (star3Tree star3Challenges).leafCount

end Interactive.SpecialSoundnessTests
