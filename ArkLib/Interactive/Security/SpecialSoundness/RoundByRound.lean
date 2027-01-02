/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.SpecialSoundness.Basic
public import ArkLib.Interactive.Security.RoundByRound.Extraction
public import ArkLib.Interactive.Security.RoundByRound.Soundness

/-!
# Special soundness and round-by-round soundness

Special soundness asks for an extractor that reads a witness off a tree of accepting transcripts
(`ArkLib.Interactive.Security.SpecialSoundness.Basic`). Round-by-round soundness bounds, at every
challenge, the probability that a false state becomes true
(`ArkLib.Interactive.Security.RoundByRound.Soundness`). This file relates the two.

**From special soundness to round-by-round soundness.** Let the protocol be special sound for a
tree shape `S`. Define the state at a partial transcript as "an accepting tree of the residual
shape exists below this prefix" (`AcceptingTreeBelow`). An accepting tree exists below a prefix
exactly when the moves with an accepting tree below them form a qualified set for the shape of
the node (`acceptingTreeBelow_node`). So if the state before a challenge is false, the challenges
that make it true form an unqualified set, and its probability is at most the error of the node
shape (`NodeShape.error`). The same state, with accepting trees as intermediate witnesses, gives
round-by-round knowledge soundness.

**From small bad-challenge sets to special soundness.** Conversely, let `F` be a knowledge state
function whose bad-challenge set (`KnowledgeStateFunction.badChallenge`) has fewer than `k n`
elements at every prefix at the challenge node `n`. Then `F` gives a `k`-special-soundness
extractor: from the leaves back to the root, take at each node the first child, in index order,
whose extracted witness makes the state true before the move (`KnowledgeStateFunction.extractTree`).
`k` distinct children cannot all be bad, so such a child exists. For a sum-check round the bad
challenges are the roots of a nonzero polynomial of degree at most `d`, which gives the usual
`(d + 1)`-special soundness.

**Relation to the literature.** With threshold shapes `TreeShape.threshold k`, uniform challenges
and `NodeShape.threshold_error_le`, `rbrSoundnessUsing_of_specialSoundness` is Theorem 1.1 of
[BGTZ23]: `(k₁, …, k_μ)`-special soundness gives round-by-round soundness with error
`(kᵢ - 1) / |Cᵢ|` in round `i`.

`rbrKnowledgeSoundnessUsing_of_specialSoundness` is not a theorem of [BGTZ23]. Theorem 1.3 there
shows the opposite for their notion: assuming P ≠ NP, special soundness does not imply
round-by-round knowledge soundness when the extractor must be efficient. The Lean notion
`rbrKnowledgeSoundnessUsing` is statistical: the backward maps of a knowledge state function may
use classical choice, and the implication holds for it. This is what the theorem proves. The
knowledge state function it builds, `acceptingTreeKnowledgeStateFunction`, is therefore
noncomputable and gives no efficient extractor.

The converse,
`KnowledgeStateFunction.specialSoundnessWithExtractor_threshold_of_card_badChallenge_lt`, follows
the counting argument behind Theorem 1.2 of [BGTZ23], with a different extraction interface and
no bound on the running time of the extractor. [ACK21] and [AFK22] derive ordinary knowledge
soundness from special soundness by rewinding. This file does not treat rewinding.

## Main definitions

* `AcceptingTreeBelow S validOutput pathPrefix history stmt`: a tree of the residual shape
  below the prefix conforms and has valid output witnesses at all its leaves.
* `acceptingTreeStateFunction`: the state function "an accepting tree exists below this prefix".
* `acceptingTreeKnowledgeStateFunction`: the knowledge state function whose intermediate
  witnesses are trees below the prefix, chosen classically.
* `KnowledgeStateFunction.firstLeafExtractor`: backward extraction along the first leaf of a tree.
* `KnowledgeStateFunction.extractTreeWitness`, `KnowledgeStateFunction.extractTree`: the tree
  extractor of a knowledge state function with a decidable state.

## Main statements

* `acceptingTreeBelow_node`, `acceptingTreeBelow_leaf`, `acceptingTreeBelow_root`: the recursion
  of accepting trees.
* `rbrSoundnessUsing_of_specialSoundness`: special soundness with node errors at most `ε` gives
  round-by-round soundness with error `ε`.
* `rbrKnowledgeSoundnessUsing_of_specialSoundness`: the same for round-by-round knowledge
  soundness.
* `KnowledgeStateFunction.specialSoundnessWithExtractor_of_isEmpty_challengeNode`: without
  challenges, a knowledge state function gives special soundness for every shape.
* `KnowledgeStateFunction.extractAlong_mem_or_badChallengeAlong`: one valid transcript gives a
  valid witness or meets a bad challenge.
* `KnowledgeStateFunction.specialSoundnessWithExtractor_of_not_qualified_badChallenge`: if no
  bad-challenge set is qualified, `extractTree` is a special-soundness extractor.
* `KnowledgeStateFunction.specialSoundnessWithExtractor_threshold_of_card_badChallenge_lt`:
  bad-challenge sets with fewer than `k n` elements give `k`-special soundness.

## Implementation notes

* The state of `rbrSoundnessUsing_of_specialSoundness` is a proposition. It needs no extractor
  beyond the existence in `specialSoundness`.
* `acceptingTreeKnowledgeStateFunction` is a proof device. Its step map chooses an accepting tree
  with `Classical.epsilon`, so `rbrKnowledgeSoundnessUsing_of_specialSoundness` gives no
  efficient extractor. It is the one `noncomputable` definition of the file.
* With the break form of a witness type (`WitIn stmt ⊕ Break stmt` and the relation
  `Sum.elim (relIn stmt) (isBreak stmt)`), round-by-round knowledge soundness from special
  soundness says nothing when every statement has a valid break, that is, some `b : Break stmt`
  with `isBreak stmt b`. Then the constant extractor returning that break is a special-soundness
  extractor for every shape.
* `extractTree` works for every tree shape and is computable when the state is decidable. If no
  child qualifies at some node, it returns `none`. Its witness type is therefore `Option`, with
  the relation `fun stmt o => ∃ w, o = some w ∧ relIn stmt w`, as for every fallible extractor
  (`ArkLib.Interactive.Security.SpecialSoundness.Basic`). The recursion descends through
  `KnowledgeStateFunction.child`, so each step reads the state at the root cursor of the
  residual protocol and needs no cast.
* The general condition of `specialSoundnessWithExtractor_of_not_qualified_badChallenge` is that
  the bad-challenge set at every challenge prefix is not qualified for the node shape. For
  `threshold k` this is "fewer than `k n` elements".

## References

* [Block, A. R., Garreta, A., Tiwari, P. R., and Zając, M., *On Soundness Notions for Interactive
    Oracle Proofs*, ePrint 2023/1256][BGTZ23]
* [Attema, T., Cramer, R., and Kohl, L., *A Compressed Σ-Protocol Theory for Lattices*, CRYPTO
    2021, ePrint 2021/307][ACK21]
* [Attema, T., Fehr, S., and Klooß, M., *Fiat–Shamir Transformation of Multi-Round Interactive
    Proofs*, TCC 2022, ePrint 2021/1377][AFK22]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

/-! ### Probability of an unqualified set -/

namespace NodeShape

variable {C : Type}

/-- **An event inside an unqualified set has probability at most the error.** If every outcome
of the event lies in `T`, and `T` is not qualified whenever the event can happen, the event has
probability at most the error of `Γ`. -/
theorem prEvent_le_error_of_imp (Γ : NodeShape C) (draw : ProbComp C) (E : C → Prop)
    (T : Set C) (hE : ∀ x, E x → x ∈ T) (hT : (∃ x, E x) → ¬ Γ.Qualified T) :
    Pr{let x ← draw}[E x] ≤ Γ.error draw := by
  let _ : MeasurableSpace C := ⊤
  by_cases hex : ∃ x, E x
  · calc Pr{let x ← draw}[E x] ≤ Pr{let x ← draw}[x ∈ T] := prEvent_mono _ _ _ hE
      _ = 𝒟[draw] T := prEvent_eq_evalDist draw _ measurable_from_top
      _ ≤ Γ.error draw := Γ.le_error draw (hT hex)
  · calc Pr{let x ← draw}[E x] ≤ Pr{let x ← draw}[x ∈ (∅ : Set C)] :=
          prEvent_mono _ _ _ fun x hx => (hex ⟨x, hx⟩).elim
      _ = 𝒟[draw] ∅ := prEvent_eq_evalDist draw _ measurable_from_top
      _ = 0 := MeasureTheory.measure_empty
      _ ≤ Γ.error draw := zero_le

/-- The image of a threshold shape under an equivalence is not qualified on a set with fewer
than `k` elements. -/
theorem not_qualified_map_threshold_of_encard_lt {C' : Type} (e : C ≃ C') (k : ℕ) {T : Set C'}
    (hT : T.encard < k) : ¬ ((threshold C k).map e).Qualified T := by
  classical
  rintro ⟨c, hc, hmem⟩
  have hinj : Function.Injective c := Function.Injective.of_comp hc
  have hcard : ((Finset.univ.image c : Finset C') : Set C').encard = k := by
    have hk : Fintype.card ((threshold C k).map e).Index = k :=
      (@Fintype.card_congr' ((threshold C k).map e).Index (Fin k) _ (Fin.fintype k) rfl).trans
        (Fintype.card_fin k)
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, hk]
  have hsub : ((Finset.univ.image c : Finset C') : Set C') ⊆ T := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact hmem i
  exact absurd (hcard ▸ Set.encard_le_encard hsub) (not_le.mpr hT)

end NodeShape

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-! ### Accepting trees below a prefix -/

section AcceptingTrees

variable {protocol : FreeM P Unit} {StmtIn : Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}

/-- **An accepting tree below a prefix.** Some tree of the residual protocol below the cursor
`pathPrefix`, of the residual shape `S.at pathPrefix`, conforms, and every leaf value is a valid
output witness at the transcript that completes `history` with the leaf's path. -/
def AcceptingTreeBelow (S : TreeShape roles protocol)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    {t : FreeM P Unit} (pathPrefix : Cursor.Spine protocol t)
    (history : PartialTranscriptAt roles pathPrefix) (stmt : StmtIn) : Prop :=
  ∃ tree : TranscriptTree roles t (S.at pathPrefix)
      (fun tr => W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr)),
    tree.Conforms ∧ tree.AllLeaves fun _ w => validOutput stmt _ w

/-- The existence of an accepting tree does not depend on how the shape is presented. -/
private theorem exists_accepting_congr {t : FreeM P Unit} {S₁ S₂ : TreeShape roles t}
    (h : S₁ = S₂) {Leaf : Generic.Transcript roles t → Type}
    (p : (tr : Generic.Transcript roles t) → Leaf tr → Prop) :
    (∃ tree : TranscriptTree roles t S₁ Leaf, tree.Conforms ∧ tree.AllLeaves p) ↔
      ∃ tree : TranscriptTree roles t S₂ Leaf, tree.Conforms ∧ tree.AllLeaves p := by
  subst h
  rfl

/-- The existence of an accepting tree does not depend on how the transcripts at its leaves are
presented. -/
private theorem exists_accepting_reindex {t : FreeM P Unit} {S : TreeShape roles t} {T : Type}
    (f g : Generic.Transcript roles t → T) (h : ∀ tr, f tr = g tr) (L : T → Type)
    (p : (x : T) → L x → Prop) :
    (∃ tree : TranscriptTree roles t S (fun tr => L (f tr)),
        tree.Conforms ∧ tree.AllLeaves fun tr => p (f tr)) ↔
      ∃ tree : TranscriptTree roles t S (fun tr => L (g tr)),
        tree.Conforms ∧ tree.AllLeaves fun tr => p (g tr) := by
  obtain rfl : f = g := funext h
  rfl

variable (S : TreeShape roles protocol)
  (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)

/-- **The recursion of accepting trees.** An accepting tree exists below a prefix at a node
exactly when the moves that have an accepting tree below them form a qualified set for the shape
of the node. At a prover move the shape is `single`, so this says that some message has an
accepting tree below it. -/
theorem acceptingTreeBelow_node {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next))
    (history : PartialTranscriptAt roles pathPrefix) (stmt : StmtIn) :
    AcceptingTreeBelow S validOutput pathPrefix history stmt ↔
      (S.at pathPrefix).rootShape.Qualified {x | AcceptingTreeBelow S validOutput
        (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history x) stmt} := by
  constructor
  · rintro ⟨tree, hconf, hacc⟩
    exact ⟨tree.moves, hconf.1, fun i =>
      (exists_accepting_congr (TreeShape.at_comp pathPrefix _ S).symm _).mp
        ⟨tree.child i, hconf.2 i, hacc i⟩⟩
  · rintro ⟨c, hc, h⟩
    choose children hconf hacc using fun i =>
      (exists_accepting_congr (TreeShape.at_comp pathPrefix _ S) _).mp (h i)
    exact ⟨TranscriptTree.node c children, ⟨hc, hconf⟩, hacc⟩

/-- **At a leaf, an accepting tree is a valid output witness** at the completed transcript. -/
theorem acceptingTreeBelow_leaf (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩))
    (history : PartialTranscriptAt roles pathPrefix) (stmt : StmtIn) :
    AcceptingTreeBelow S validOutput pathPrefix history stmt ↔
      ∃ w, validOutput stmt (PartialTranscriptAt.complete roles pathPrefix history) w :=
  ⟨fun ⟨w, _, hw⟩ => ⟨w, hw⟩, fun ⟨w, hw⟩ => ⟨w, trivial, hw⟩⟩

/-- **At the root, an accepting tree is a conforming tree of the protocol** whose leaves are
valid output witnesses: the hypothesis of special soundness. -/
theorem acceptingTreeBelow_root (stmt : StmtIn) :
    AcceptingTreeBelow S validOutput (.root protocol) ⟨⟩ stmt ↔
      ∃ tree : TranscriptTree roles protocol S (W stmt),
        tree.Conforms ∧ tree.AllLeaves (validOutput stmt) :=
  exists_accepting_reindex (PartialTranscriptAt.completeWith roles (.root protocol) ⟨⟩) id
    (PartialTranscriptAt.completeWith_root roles) (W stmt) (validOutput stmt)

end AcceptingTrees

/-! ### Special soundness implies round-by-round soundness -/

section RoundByRoundSoundness

variable {protocol : FreeM P Unit} {StmtIn : Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type} {WitIn : StmtIn → Type}
  {S : TreeShape roles protocol} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}

variable (S relIn validOutput) in
/-- **The state function of accepting trees**: the state at a prefix is "an accepting tree exists
below this prefix" (`AcceptingTreeBelow`). Special soundness gives the empty-transcript
condition. The other two conditions need no hypothesis. -/
def acceptingTreeStateFunction (hss : specialSoundness roles S relIn validOutput) :
    StateFunction roles protocol StmtIn {stmt | ∃ w, relIn stmt w}
      (fun stmt tr => ∃ w, validOutput stmt tr w) where
  toFun pathPrefix history stmt := AcceptingTreeBelow S validOutput pathPrefix history stmt
  emptyTranscript stmt h := by
    obtain ⟨E, hE⟩ := hss
    obtain ⟨tree, hconf, hacc⟩ := (acceptingTreeBelow_root S validOutput stmt).mp h
    exact ⟨E stmt tree, hE stmt tree hconf hacc⟩
  proverMove pathPrefix history stmt hown hfalse x htrue :=
    hfalse ((acceptingTreeBelow_node S validOutput pathPrefix history stmt).mpr
      ⟨fun _ => x, MoveShape.good_of_sender _ hown _, fun _ => htrue⟩)
  fullTranscript pathPrefix history stmt hfalse hacc :=
    hfalse ((acceptingTreeBelow_leaf S validOutput pathPrefix history stmt).mpr hacc)

/-- **Special soundness implies round-by-round soundness.** Let the protocol be special sound for
the tree shape `S`, and let the node shape at every challenge cursor have error at most `ε` of its
challenge node under the draw `draw`. Then the protocol is round-by-round sound for the language
of statements with a witness and the leaf condition "some valid output witness exists", with
error `ε`. The state function is "an accepting tree exists below this prefix"
(`acceptingTreeStateFunction`).

With `S := TreeShape.threshold k`, uniform challenges and `NodeShape.threshold_error_le`,
`(k₁, …, k_μ)`-special soundness gives round-by-round soundness with error `(kᵢ - 1) / |Cᵢ|` at
the challenge node `i`. -/
theorem rbrSoundnessUsing_of_specialSoundness (hss : specialSoundness roles S relIn validOutput)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (ε : ChallengeNode roles protocol → ℝ≥0∞)
    (hε : ∀ {a : P.A} {next : P.B a → FreeM P Unit}
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver),
      (S.at pathPrefix).rootShape.error (sampleAt roles draw pathPrefix h) ≤
        ε (spineChallenge roles pathPrefix h)) :
    rbrSoundnessUsing roles protocol {stmt | ∃ w, relIn stmt w}
      (fun stmt tr => ∃ w, validOutput stmt tr w) draw ε := by
  refine ⟨acceptingTreeStateFunction S relIn validOutput hss,
    fun stmt _ a next pathPrefix h history => ?_⟩
  refine le_trans (NodeShape.prEvent_le_error_of_imp (S.at pathPrefix).rootShape _ _
    {x | AcceptingTreeBelow S validOutput (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc roles pathPrefix history x) stmt}
    (fun _ hx => hx.2) fun ⟨_, hx⟩ hq =>
      hx.1 ((acceptingTreeBelow_node S validOutput pathPrefix history stmt).mpr hq))
    (hε pathPrefix h)

end RoundByRoundSoundness

/-! ### Special soundness implies round-by-round knowledge soundness -/

section RoundByRoundKnowledgeSoundness

variable {protocol : FreeM P Unit} {StmtIn : Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type} {WitIn : StmtIn → Type}
  {S : TreeShape roles protocol} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}

/-- Read a tree at the root cursor as a tree of the protocol, moving each leaf value along
`PartialTranscriptAt.completeWith_root`. -/
def _root_.Interactive.TranscriptTree.ofRootCursor (S : TreeShape roles protocol) (stmt : StmtIn)
    (tree : TranscriptTree roles protocol S
      (fun tr => W stmt (PartialTranscriptAt.completeWith roles (.root protocol) ⟨⟩ tr))) :
    TranscriptTree roles protocol S (W stmt) :=
  tree.map fun tr w => cast (congrArg (W stmt) (PartialTranscriptAt.completeWith_root roles tr)) w

/-- The leaves of `TranscriptTree.ofRootCursor` are valid when those of the tree at the root
cursor are. -/
theorem _root_.Interactive.TranscriptTree.allLeaves_ofRootCursor (stmt : StmtIn)
    (tree : TranscriptTree roles protocol S
      (fun tr => W stmt (PartialTranscriptAt.completeWith roles (.root protocol) ⟨⟩ tr)))
    (h : tree.AllLeaves fun _ w => validOutput stmt _ w) :
    (TranscriptTree.ofRootCursor S stmt tree).AllLeaves (validOutput stmt) := by
  have key : ∀ {tr₀ tr : Generic.Transcript roles protocol} (e : tr₀ = tr) (w : W stmt tr₀),
      validOutput stmt tr₀ w → validOutput stmt tr (cast (congrArg (W stmt) e) w) := by
    intro tr₀ tr e w hw
    subst e
    exact hw
  exact (TranscriptTree.allLeaves_map _ _ _).mpr
    (h.imp fun tr w hw => key (PartialTranscriptAt.completeWith_root roles tr) w hw)

variable (S relIn validOutput) in
/-- **The knowledge state function of accepting trees.** An intermediate witness at a prefix is a
tree of the residual shape below it, and the state is true when the tree conforms and its leaves
are valid output witnesses. The root map applies the special-soundness extractor `E`. One step
back applies `Classical.epsilon` to the predicate "the tree is accepting" at the earlier prefix.
When an accepting tree exists there, the step returns one. Otherwise it returns an unspecified
tree: the tree whose children all repeat the later tree only shows that the type is nonempty, and
`Classical.epsilon` need not return it. The proofs use only the first case.

This is a proof device. The choice is classical, so the state function gives no efficient
extractor. With a witness type `WitIn stmt ⊕ Break stmt` and the relation
`Sum.elim (relIn stmt) (isBreak stmt)`, if every statement has a valid break (some `b` with
`isBreak stmt b`), then special soundness holds for a constant extractor, and the resulting
round-by-round knowledge soundness says nothing. -/
noncomputable def acceptingTreeKnowledgeStateFunction
    (E : TreeExtractor roles protocol S StmtIn W WitIn)
    (hE : specialSoundnessWithExtractor roles S relIn validOutput E) :
    KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput where
  Witness stmt {t} pathPrefix history :=
    TranscriptTree roles t (S.at pathPrefix)
      (fun tr => W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr))
  toFun stmt {_} _ _ tree := tree.Conforms ∧ tree.AllLeaves fun _ w => validOutput stmt _ w
  extractRoot stmt tree := some (E stmt (TranscriptTree.ofRootCursor S stmt tree))
  extractStep stmt {a _} pathPrefix history x wit :=
    haveI : Nonempty (TranscriptTree roles (.liftBind a _) (S.at pathPrefix)
        (fun tr => W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr))) :=
      ⟨TranscriptTree.node (fun _ => x) fun _ =>
        cast (congrArg (fun S' => TranscriptTree roles _ S' _)
          (TreeShape.at_comp pathPrefix (.down (roles.toFunB a x) (.root _)) S)) wit⟩
    Classical.epsilon fun tree => tree.Conforms ∧ tree.AllLeaves fun _ w => validOutput stmt _ w
  extractLeaf _ _ _ w := w
  emptyTranscript stmt tree h :=
    ⟨_, rfl, hE stmt _ ((TranscriptTree.conforms_map _ tree).mpr h.1)
      (TranscriptTree.allLeaves_ofRootCursor stmt tree h.2)⟩
  proverMove pathPrefix history stmt hown x wit hwit :=
    Classical.epsilon_spec ((acceptingTreeBelow_node S validOutput pathPrefix history stmt).mpr
      ⟨fun _ => x, MoveShape.good_of_sender _ hown _, fun _ => ⟨wit, hwit⟩⟩)
  fullTranscript _ _ _ _ h := ⟨trivial, h⟩

/-- **Special soundness implies round-by-round knowledge soundness**, with the node-shape errors
as the round-by-round errors. The hypotheses are those of `rbrSoundnessUsing_of_specialSoundness`.
The knowledge state function is `acceptingTreeKnowledgeStateFunction`: its intermediate witnesses
are accepting trees below the prefix, chosen classically.

The statement is statistical. The knowledge state function is noncomputable and gives no
efficient extractor. Assuming P ≠ NP, an efficient version of this implication is false. With a
break form of the witness type in which every statement has a valid break, the theorem says
nothing. -/
theorem rbrKnowledgeSoundnessUsing_of_specialSoundness
    (hss : specialSoundness roles S relIn validOutput)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (ε : ChallengeNode roles protocol → ℝ≥0∞)
    (hε : ∀ {a : P.A} {next : P.B a → FreeM P Unit}
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver),
      (S.at pathPrefix).rootShape.error (sampleAt roles draw pathPrefix h) ≤
        ε (spineChallenge roles pathPrefix h)) :
    rbrKnowledgeSoundnessUsing roles protocol relIn validOutput draw ε := by
  obtain ⟨E, hE⟩ := hss
  refine ⟨acceptingTreeKnowledgeStateFunction S relIn validOutput E hE,
    fun stmt a next pathPrefix h history => ?_⟩
  refine le_trans (NodeShape.prEvent_le_error_of_imp (S.at pathPrefix).rootShape _ _
    {x | AcceptingTreeBelow S validOutput (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc roles pathPrefix history x) stmt}
    (fun _ ⟨wit, _, hwit⟩ => ⟨wit, hwit⟩) fun ⟨_, _, hnot, _⟩ hq => hnot (Classical.epsilon_spec
      ((acceptingTreeBelow_node S validOutput pathPrefix history stmt).mpr hq)))
    (hε pathPrefix h)

end RoundByRoundKnowledgeSoundness

/-! ### Protocols without challenges -/

section NoChallenges

/-- **A shape of a protocol without challenges has leaves**: every node is a prover move, whose
shape is `single`. -/
theorem TreeShape.hasLeaf_of_isEmpty_challengeNode : {protocol : FreeM P Unit} →
    [IsEmpty (ChallengeNode roles protocol)] → (S : TreeShape roles protocol) → S.HasLeaf
  | .pure _, _, _ => trivial
  | .liftBind a next, _, S => by
    have hr : owner roles a = .sender := by
      cases h : owner roles a with
      | sender => rfl
      | receiver =>
        exact (IsEmpty.false (⟨.inl ⟨⟩, h⟩ : ChallengeNode roles (.liftBind a next))).elim
    refine ⟨⟨cast (congrArg NodeShape.Index (MoveShape.toNodeShape_of_sender _ hr)).symm
      PUnit.unit⟩, fun x => ?_⟩
    have : IsEmpty (ChallengeNode roles (next (roles.toFunB a x))) :=
      ⟨fun n => IsEmpty.false (ChallengeNode.child _ n)⟩
    exact hasLeaf_of_isEmpty_challengeNode _

namespace KnowledgeStateFunction

variable {protocol : FreeM P Unit} {StmtIn : Type} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
  (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)

/-- **One valid transcript gives a valid witness or meets a bad challenge** (the path form of
`extraction_failure_implies_badChallengeAlong`). Backward extraction along the transcript returns
a witness in `relIn`, or some challenge on the transcript turns a false state true. -/
theorem extractAlong_mem_or_badChallengeAlong (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) (w : W stmt tr) (hv : validOutput stmt tr w) :
    (∃ wIn ∈ F.extractAlong stmt tr w, relIn stmt wIn) ∨ F.BadChallengeAlong stmt tr w := by
  classical
  by_cases h : ∃ wIn ∈ F.extractAlong stmt tr w, relIn stmt wIn
  · exact .inl h
  · exact .inr (F.extraction_failure_implies_badChallengeAlong stmt tr w hv
      fun wit hwit hrel => h ⟨wit, hwit, hrel⟩)

/-- Without challenge nodes, no transcript meets a bad challenge from any prefix. -/
theorem not_badChallengeFrom_of_isEmpty_challengeNode [IsEmpty (ChallengeNode roles protocol)]
    (stmt : StmtIn) : {t : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol t) →
    (history : PartialTranscriptAt roles pathPrefix) → (tr : Generic.Transcript roles t) →
    (w : W stmt (PartialTranscriptAt.completeWith roles pathPrefix history tr)) →
    ¬ F.BadChallengeFrom stmt pathPrefix history tr w
  | .pure _, _, _, _, _ => fun h => h
  | .liftBind _ _, pathPrefix, history, ⟨x, tr⟩, w => by
    rintro (⟨h, -⟩ | h)
    · exact IsEmpty.false (spineChallenge roles pathPrefix h)
    · exact not_badChallengeFrom_of_isEmpty_challengeNode stmt _
        (PartialTranscriptAt.snoc roles pathPrefix history x) tr w h

/-- **Backward extraction along the first leaf of a tree**, with an `Option` witness: `none` if
the tree has no leaf or the root map fails. For a protocol without challenges every tree is one
transcript, and this is backward extraction along it. -/
def firstLeafExtractor (S : TreeShape roles protocol) :
    TreeExtractor roles protocol S StmtIn W (fun stmt => Option (WitIn stmt)) :=
  fun stmt tree => tree.leaves.head?.bind fun l => F.extractAlong stmt l.1 l.2

/-- **Without challenges, a knowledge state function gives special soundness for every shape**,
with backward extraction along the one transcript (`firstLeafExtractor`) as the extractor. The
witness type is `Option`, because the root map may fail. -/
theorem specialSoundnessWithExtractor_of_isEmpty_challengeNode
    [IsEmpty (ChallengeNode roles protocol)] (S : TreeShape roles protocol) :
    specialSoundnessWithExtractor roles S (fun stmt o => ∃ w, o = some w ∧ relIn stmt w)
      validOutput (F.firstLeafExtractor S) := by
  intro stmt tree _ hacc
  obtain ⟨l, rest, hl⟩ := List.exists_cons_of_ne_nil
    (TranscriptTree.leaves_ne_nil (TreeShape.hasLeaf_of_isEmpty_challengeNode S) tree)
  have hv : validOutput stmt l.1 l.2 :=
    (TranscriptTree.allLeaves_iff_forall_mem_leaves _ tree).mp hacc l
    (by rw [hl]; exact List.mem_cons_self)
  obtain ⟨wIn, hw, hrel⟩ | hbad := F.extractAlong_mem_or_badChallengeAlong stmt l.1 l.2 hv
  · refine ⟨wIn, ?_, hrel⟩
    simp only [firstLeafExtractor, hl, List.head?_cons, Option.bind_some]
    exact hw
  · exact (F.not_badChallengeFrom_of_isEmpty_challengeNode stmt _ _ _ _ hbad).elim

end KnowledgeStateFunction

end NoChallenges

/-! ### Small bad-challenge sets give special soundness -/

section TreeExtraction

namespace KnowledgeStateFunction

variable {StmtIn : Type}

/-- **The witness that a knowledge state function extracts from a tree**, at the root cursor. At a
leaf it is the leaf map of the output witness. At a node it is the first child, in index order,
whose extracted witness exists and makes the state true before the move, after the step map;
`none` if no child does. `decState` decides the state. -/
def extractTreeWitness (stmt : StmtIn) : {protocol : FreeM P Unit} →
    {W : StmtIn → Generic.Transcript roles protocol → Type} → {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop} →
    (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput) →
    (decState : ∀ {t : FreeM P Unit} (pathPrefix : Cursor.Spine protocol t)
      (history : PartialTranscriptAt roles pathPrefix) (w : F.Witness stmt pathPrefix history),
      Decidable (F.toFun stmt pathPrefix history w)) →
    {S : TreeShape roles protocol} → TranscriptTree roles protocol S (W stmt) →
    Option (F.Witness stmt (.root protocol) ⟨⟩)
  | .pure _, _, _, _, _, F, _, _, tree => some (F.extractLeaf stmt (.root _) ⟨⟩ tree)
  | .liftBind _ _, _, _, _, _, F, decState, S, tree =>
    (FinEnum.toList S.rootShape.Index).findSome? fun i =>
      ((extractTreeWitness stmt (F.child (tree.moves i))
          (fun pathPrefix history w =>
            decState (.down _ pathPrefix) ⟨⟨tree.moves i, rfl⟩, history⟩ w)
          (tree.child i)).map (F.extractStep stmt (.root _) ⟨⟩ (tree.moves i))).filter
        fun w => @decide _ (decState (.root _) ⟨⟩ w)

/-- If some element of `l` has a value under `g` that satisfies `p`, the first filtered value
exists and satisfies `p`. -/
private theorem exists_findSome?_filter {α β : Type} {l : List α} {g : α → Option β}
    {p : β → Bool} {a : α} {b : β} (ha : a ∈ l) (hg : g a = some b) (hp : p b = true) :
    ∃ c, l.findSome? (fun x => (g x).filter p) = some c ∧ p c = true := by
  have hsome : (l.findSome? fun x => (g x).filter p).isSome :=
    List.findSome?_isSome_iff.mpr ⟨a, ha, by simp [hg, hp]⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨_, -, hx⟩ := List.exists_of_findSome?_eq_some hc
  exact ⟨c, hc, (Option.filter_eq_some_iff.mp hx).2⟩

variable {protocol : FreeM P Unit} {WitIn : StmtIn → Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
  (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput)

/-- **The tree extractor of a knowledge state function** with a decidable state: the root map
applied to `extractTreeWitness`. At each node it takes the first child, in index order, whose
extracted witness makes the state true before the move. It is defined for every shape, and it
is a special-soundness extractor when no bad-challenge set is qualified
(`specialSoundnessWithExtractor_of_not_qualified_badChallenge`), in particular for
`TreeShape.threshold k` when every bad-challenge set has fewer than `k n` elements
(`specialSoundnessWithExtractor_threshold_of_card_badChallenge_lt`). -/
def extractTree
    [decState : ∀ stmt {t : FreeM P Unit} (pathPrefix : Cursor.Spine protocol t)
      (history : PartialTranscriptAt roles pathPrefix) (w : F.Witness stmt pathPrefix history),
      Decidable (F.toFun stmt pathPrefix history w)]
    (S : TreeShape roles protocol) :
    TreeExtractor roles protocol S StmtIn W (fun stmt => Option (WitIn stmt)) :=
  fun stmt tree =>
    (F.extractTreeWitness stmt (fun pathPrefix history w => decState stmt pathPrefix history w)
      tree).bind (F.extractRoot stmt)

/-- **The extracted witness of an accepting tree makes the root state true**, when no bad-challenge
set is qualified for the node shape. By induction from the leaves: at a leaf it is
`fullTranscript`, at a prover move `proverMove`, and at a challenge node some child's challenge is
not bad, because the challenges of the children form a good family. -/
theorem extractTreeWitness_spec (stmt : StmtIn) : {protocol : FreeM P Unit} →
    {W : StmtIn → Generic.Transcript roles protocol → Type} → {WitIn : StmtIn → Type} →
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop} →
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop} →
    (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput) →
    (decState : ∀ {t : FreeM P Unit} (pathPrefix : Cursor.Spine protocol t)
      (history : PartialTranscriptAt roles pathPrefix) (w : F.Witness stmt pathPrefix history),
      Decidable (F.toFun stmt pathPrefix history w)) →
    {S : TreeShape roles protocol} →
    (∀ (a : P.A) (next : P.B a → FreeM P Unit)
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (_ : owner roles a = .receiver)
      (history : PartialTranscriptAt roles pathPrefix),
      ¬ (S.at pathPrefix).rootShape.Qualified (F.badChallenge pathPrefix history stmt)) →
    (tree : TranscriptTree roles protocol S (W stmt)) → tree.Conforms →
    tree.AllLeaves (validOutput stmt) →
    ∃ v, F.extractTreeWitness stmt decState tree = some v ∧ F.toFun stmt (.root protocol) ⟨⟩ v
  | .pure _, _, _, _, _, F, _, _, _, tree, _, hacc =>
    ⟨_, rfl, F.fullTranscript (.root _) ⟨⟩ stmt tree hacc⟩
  | .liftBind a next, _, _, _, _, F, decState, S, hbad, tree, hconf, hacc => by
    have ih := fun i => extractTreeWitness_spec stmt (F.child (tree.moves i))
      (fun pathPrefix history w => decState (.down _ pathPrefix) ⟨⟨tree.moves i, rfl⟩, history⟩ w)
      (S := S.child (roles.toFunB a (tree.moves i)))
      (fun a' next' pathPrefix h history =>
        hbad a' next' (.down _ pathPrefix) h ⟨⟨tree.moves i, rfl⟩, history⟩)
      (tree.child i) (hconf.2 i) (hacc i)
    choose v hv hstate using ih
    -- Some child's extracted witness makes the state before the move true.
    have hgood : ∃ i, F.toFun stmt (.root _) ⟨⟩
        (F.extractStep stmt (.root _) ⟨⟩ (tree.moves i) (v i)) := by
      cases hown : owner roles a with
      | sender =>
        let i₀ : S.rootShape.Index :=
          cast (congrArg NodeShape.Index (MoveShape.toNodeShape_of_sender _ hown)).symm PUnit.unit
        exact ⟨i₀, F.proverMove (.root _) ⟨⟩ stmt hown (tree.moves i₀) (v i₀) (hstate i₀)⟩
      | receiver =>
        by_contra hnone
        exact hbad a next (.root _) hown ⟨⟩
          ⟨tree.moves, hconf.1, fun i => ⟨v i, not_exists.mp hnone i, hstate i⟩⟩
    obtain ⟨i, hi⟩ := hgood
    obtain ⟨u, hu, hdec⟩ := exists_findSome?_filter (FinEnum.mem_toList i)
      (g := fun i => (extractTreeWitness stmt (F.child (tree.moves i))
        (fun pathPrefix history w => decState (.down _ pathPrefix) ⟨⟨tree.moves i, rfl⟩, history⟩ w)
        (tree.child i)).map (F.extractStep stmt (.root _) ⟨⟩ (tree.moves i)))
      (p := fun w => @decide _ (decState (.root _) ⟨⟩ w))
      (congrArg (Option.map (F.extractStep stmt (.root _) ⟨⟩ (tree.moves i))) (hv i))
      (@decide_eq_true _ (decState _ _ _) hi)
    exact ⟨u, hu, @of_decide_eq_true _ (decState _ _ _) hdec⟩

/-- **No qualified bad-challenge set gives special soundness with `extractTree`.** If, at every
challenge prefix, the bad challenges of `F` do not form a qualified set for the node shape of `S`,
then `F.extractTree S` is a special-soundness extractor for `S`, with the `Option` form of
`relIn`. -/
theorem specialSoundnessWithExtractor_of_not_qualified_badChallenge
    [decState : ∀ stmt {t : FreeM P Unit} (pathPrefix : Cursor.Spine protocol t)
      (history : PartialTranscriptAt roles pathPrefix) (w : F.Witness stmt pathPrefix history),
      Decidable (F.toFun stmt pathPrefix history w)]
    (S : TreeShape roles protocol)
    (hbad : ∀ stmt (a : P.A) (next : P.B a → FreeM P Unit)
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (_ : owner roles a = .receiver)
      (history : PartialTranscriptAt roles pathPrefix),
      ¬ (S.at pathPrefix).rootShape.Qualified (F.badChallenge pathPrefix history stmt)) :
    specialSoundnessWithExtractor roles S (fun stmt o => ∃ w, o = some w ∧ relIn stmt w)
      validOutput (F.extractTree S) := by
  intro stmt tree hconf hacc
  obtain ⟨v, hv, hstate⟩ := F.extractTreeWitness_spec stmt
    (fun pathPrefix history w => decState stmt pathPrefix history w) (hbad stmt) tree hconf hacc
  obtain ⟨w, hw, hrel⟩ := F.emptyTranscript stmt v hstate
  refine ⟨w, ?_, hrel⟩
  simp only [extractTree, hv, Option.bind_some]
  exact hw

/-- **Small bad-challenge sets give `k`-special soundness** (the converse direction for
thresholds). If, at every challenge prefix at the challenge node `n`, the bad challenges of `F`
number fewer than `k n`, then `F.extractTree (TreeShape.threshold k)` is a `k`-special-soundness
extractor, with the `Option` form of `relIn`. For a sum-check round the bad challenges are the
roots of a nonzero polynomial of degree at most `d`, so the round is `(d + 1)`-special sound. -/
theorem specialSoundnessWithExtractor_threshold_of_card_badChallenge_lt
    [∀ stmt {t : FreeM P Unit} (pathPrefix : Cursor.Spine protocol t)
      (history : PartialTranscriptAt roles pathPrefix) (w : F.Witness stmt pathPrefix history),
      Decidable (F.toFun stmt pathPrefix history w)]
    (k : ChallengeNode roles protocol → ℕ)
    (hbad : ∀ stmt (a : P.A) (next : P.B a → FreeM P Unit)
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
      (history : PartialTranscriptAt roles pathPrefix),
      (F.badChallenge pathPrefix history stmt).encard < k (spineChallenge roles pathPrefix h)) :
    kSpecialSoundnessWithExtractor roles k (fun stmt o => ∃ w, o = some w ∧ relIn stmt w)
      validOutput (F.extractTree (TreeShape.threshold k)) := by
  refine F.specialSoundnessWithExtractor_of_not_qualified_badChallenge _
    fun stmt a next pathPrefix h history hq => ?_
  rw [show ((TreeShape.threshold k).at pathPrefix).rootShape = _ from
    TreeShape.at_ofNodes_rootShape _ pathPrefix h] at hq
  exact NodeShape.not_qualified_map_threshold_of_encard_lt _ _
    (hbad stmt a next pathPrefix h history) hq

end KnowledgeStateFunction

end TreeExtraction

end Interactive
