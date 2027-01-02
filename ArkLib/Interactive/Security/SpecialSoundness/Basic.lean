/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Quang Dao
-/
module

public import ArkLib.Interactive.TranscriptTree
public import ArkLib.Interactive.Security.Soundness

/-!
# Special soundness

A public-coin protocol is *special sound* when an extractor computes a valid input witness from
every tree of accepting transcripts of a prescribed shape. [ACK21] states it for Σ-protocols and
multi-round protocols. In paraphrase:

```text
Definition 7 (k-special soundness). A 3-move protocol Π for a relation R is k-special sound if
  there is a polynomial-time algorithm that, given k accepting transcripts (a, c₁, z₁), …,
  (a, c_k, z_k) with common first message a and pairwise distinct challenges c₁, …, c_k,
  outputs a witness w with (x; w) ∈ R.
Definition 9 (tree of transcripts). A (k₁, …, k_μ)-tree of transcripts of a (2μ + 1)-move
  protocol is a set of k₁ ⋯ k_μ transcripts arranged in a tree: the nodes are the prover's
  messages, the edges are the verifier's challenges, every node at depth i has precisely kᵢ
  children with pairwise distinct challenges, and every root-to-leaf path is a transcript.
Definition 10 ((k₁, …, k_μ)-special soundness). Π is (k₁, …, k_μ)-special sound if there is a
  polynomial-time algorithm that, given a statement x and a (k₁, …, k_μ)-tree of accepting
  transcripts, outputs a witness w with (x; w) ∈ R.
```

[AFR23] replaces "kᵢ pairwise distinct challenges" by an arbitrary monotone structure on the
challenge set of each round, and [FMN24] uses the star-shaped trees of coordinate-wise special
soundness.

## From the paper to the Lean definition

* **Shapes.** A `NodeShape C` (`ArkLib.Interactive.TranscriptTree.NodeShape`) is the index type
  of the children of a node and the families of challenges that qualify: `NodeShape.threshold C k`
  is "`k` pairwise distinct challenges", and `NodeShape.star` is the star of coordinate-wise
  special soundness. A `TreeShape roles protocol` puts a node shape at every challenge node.
  `TreeShape.threshold k` puts `threshold (k n)` at node `n`. It is the tree of Definition 9 when
  every `k n` is positive and at most the number of challenges at `n` ([AFK22] requires the
  challenge set to be large enough for the branching factor). Because a challenge node records
  the prover messages before it, `k n` may depend on them. The `(k₁, …, k_μ)` of Definition 10 is
  the case where `k n` depends only on the round of `n`. `TreeShape.path` asks for one child
  everywhere.
* **Trees.** `TranscriptTree roles protocol S Leaf` (`ArkLib.Interactive.TranscriptTree`) is the
  tree of transcripts of shape `S`: the children of a node are indexed by the index type of the
  node's shape, as in the papers. `tree.Conforms` says that the challenges at every node form a
  good family. Its leaf values are the *output witnesses*: a leaf with transcript `tr` holds a
  value of `W stmt tr`, as for `KnowledgeStateFunction`.
* **Accepting trees.** "Accepting" is `tree.AllLeaves (validOutput stmt)`, where
  `validOutput stmt tr w` says that `w` is a valid output witness at the transcript `tr`. It is
  the parameter of the same name in `rbrKnowledgeSoundnessUsing`. For a verifier,
  `Verifier.specialSoundnessWithExtractor` and `OracleVerifier.specialSoundnessWithExtractor`
  instantiate it with `validAcceptance`, as the round-by-round definitions do.
* **Extractors.** A `TreeExtractor` is a total function from a statement and a tree to an input
  witness. `specialSoundnessWithExtractor` names the extractor. `specialSoundness` asks for some
  extractor.

## Extractors that can fail

A tree extractor is total. An extractor that can fail, or that may return a break of a
computational assumption instead of a witness, is a total extractor at a larger witness type:

* **Failure.** Take the witness type `fun stmt => Option (WitIn stmt)` and the relation
  `fun stmt o => ∃ w, o = some w ∧ relIn stmt w`. `specialSoundnessWithExtractor.mapInput` with
  `some` turns a total extractor into one of this form.
* **Breaks.** Take the witness type `fun stmt => WitIn stmt ⊕ Break stmt` and the relation
  `fun stmt => Sum.elim (relIn stmt) (isBreak stmt)`.

Totality keeps composition a plain map: the extractor of a composed protocol maps the suffix
extractor over the leaves of the prefix tree (`TranscriptTree.appendEquiv`, `TranscriptTree.map`)
and applies the prefix extractor. With `Option`-valued extractors it would need a traversal of the
children `(i : Index) → _` of every node.

## Degenerate shapes

The definitions accept every shape, and two kinds of shape make the property say something other
than the papers do.

* **Infeasible thresholds.** A threshold larger than the number of challenges at a node `n`
  excludes every tree that visits `n`. A prover message can route a tree around `n`, so this
  rules out only the trees through `n`. If no tree conforms to `S` at all, every extractor
  satisfies `specialSoundnessWithExtractor` for every relation
  (`specialSoundnessWithExtractor_of_forall_not_conforms`). For example, in a protocol with one
  Boolean challenge, no tree has three distinct challenges there, so
  `kSpecialSoundnessWithExtractor` with `k = 3` holds trivially.
* **Nodes without children.** If `k n = 0` at a challenge node `n`, the node has no children, and
  its subtree has no leaves. If every path of a tree ends in such a node, its `AllLeaves`
  hypothesis holds vacuously, so the extractor must return a valid witness without any accepting
  transcript. `TreeShape.HasLeaf` excludes this case, but it does not make the shape feasible: a
  shape with `HasLeaf` may still have no conforming tree.

Thresholds may depend on the path to a node; that is not a degeneracy. The correspondence with the
papers holds for thresholds that are positive and at most the number of challenges at every node
that a tree can visit.

## Differences from the papers

* `specialSoundness` asks only that some function from trees to witnesses exist. By itself it
  gives neither a computable extractor nor a complexity bound. `specialSoundnessWithExtractor`
  names the extractor, so a caller can inspect its definition and, when it is computable, run and
  measure it.
* The extractor has no running-time bound. As for every extractor in `Interactive/Security`,
  the maps here are functions with no time bound, and measured extraction attaches budgets
  separately.
* The leaves carry output witnesses and `validOutput` may depend on them, so the definition
  covers reductions as well as proofs: for a proof system take `W stmt tr := Unit`.
* For a plain verifier that queries an ambient oracle, `validAcceptance` lets each leaf accept
  from its own oracle state. The hypothesis is then weaker than "all leaves accept under one
  oracle", and the property is stronger than the textbook one. It is the textbook property for
  verifiers over the empty oracle spec, which includes every `Choreo` verifier.

## Main definitions

* `TreeExtractor`, with the adapters `TreeExtractor.comap` and `TreeExtractor.mapInput`.
* `specialSoundnessWithExtractor`, `specialSoundness`: special soundness for a shape, with a
  named extractor or with some extractor.
* `kSpecialSoundnessWithExtractor`: `k`-special soundness, the shape `TreeShape.threshold k`.
* `Verifier.specialSoundnessWithExtractor`, `OracleVerifier.specialSoundnessWithExtractor`:
  the verifier forms, with the input and output relations as sets.

## Main statements

* `specialSoundnessWithExtractor_path_iff`: special soundness for the path shape is extraction
  from one accepting transcript.
* `specialSoundnessWithExtractor.weakenInput`, `specialSoundnessWithExtractor.restrictOutput`,
  `specialSoundnessWithExtractor.comap`, `specialSoundnessWithExtractor.mapInput`,
  `specialSoundnessWithExtractor.condition`: the adapters.
* `specialSoundness_of_withExtractor`: a named extractor witnesses `specialSoundness`.
* `specialSoundnessWithExtractor_of_forall_not_conforms`: a shape that no tree has makes every
  extractor satisfy the definition.

## References

* [Attema, T., Cramer, R., and Kohl, L., *A Compressed Σ-Protocol Theory for Lattices*, CRYPTO
    2021, ePrint 2021/307][ACK21]
* [Attema, T., Fehr, S., and Klooß, M., *Fiat–Shamir Transformation of Multi-Round Interactive
    Proofs*, TCC 2022, ePrint 2021/1377][AFK22]
* [Attema, T., Fehr, S., and Resch, N., *Generalized Special-Sound Interactive Proofs and their
    Knowledge Soundness*, TCC 2023, ePrint 2023/818][AFR23]
* [Fenzi, G., Moghaddas, H., and Nguyen, N. K., *Lattice-Based Polynomial Commitments: Towards
    Asymptotic and Concrete Efficiency*][FMN24]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

/-! ### Extractors -/

/-- **A tree extractor**: from a statement and a tree of shape `S` whose leaves hold output
witnesses, it computes an input witness. It is total. An extractor that can fail takes
`fun stmt => Option (WitIn stmt)` as its witness type, with the relation lifted to
`fun stmt o => ∃ w, o = some w ∧ relIn stmt w`. -/
def TreeExtractor (protocol : FreeM P Unit) (S : TreeShape roles protocol) (StmtIn : Type)
    (W : StmtIn → Generic.Transcript roles protocol → Type) (WitIn : StmtIn → Type) : Type :=
  (stmt : StmtIn) → TranscriptTree roles protocol S (W stmt) → WitIn stmt

namespace TreeExtractor

variable {roles}

/-- Run an extractor on other statement and witness types: map the statement with `f`, the
output witnesses at the leaves with `output`, and the extracted witness with `input`. -/
def comap {protocol : FreeM P Unit} {S : TreeShape roles protocol} {StmtIn StmtIn' : Type}
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    {W' : StmtIn' → Generic.Transcript roles protocol → Type}
    {WitIn : StmtIn → Type} {WitIn' : StmtIn' → Type}
    (E : TreeExtractor roles protocol S StmtIn W WitIn) (f : StmtIn' → StmtIn)
    (input : ∀ x, WitIn (f x) → WitIn' x) (output : ∀ x tr, W' x tr → W (f x) tr) :
    TreeExtractor roles protocol S StmtIn' W' WitIn' :=
  fun x tree => input x (E (f x) (tree.map (output x)))

/-- Map the extracted witness with `g`. -/
def mapInput {protocol : FreeM P Unit} {S : TreeShape roles protocol} {StmtIn : Type}
    {W : StmtIn → Generic.Transcript roles protocol → Type} {WitIn WitIn' : StmtIn → Type}
    (E : TreeExtractor roles protocol S StmtIn W WitIn) (g : ∀ stmt, WitIn stmt → WitIn' stmt) :
    TreeExtractor roles protocol S StmtIn W WitIn' :=
  fun stmt tree => g stmt (E stmt tree)

end TreeExtractor

/-! ### Special soundness -/

section Definitions

variable {protocol : FreeM P Unit} {StmtIn : Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type} {WitIn : StmtIn → Type}

/-- **Special soundness with the extractor `E`, for trees of shape `S`.** For every statement
and every tree that conforms to `S` and whose leaf values are valid output witnesses at their
transcripts, `E` returns a witness in the input relation. -/
def specialSoundnessWithExtractor (S : TreeShape roles protocol)
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (E : TreeExtractor roles protocol S StmtIn W WitIn) : Prop :=
  ∀ stmt (tree : TranscriptTree roles protocol S (W stmt)),
    tree.Conforms → tree.AllLeaves (validOutput stmt) → relIn stmt (E stmt tree)

/-- **Special soundness for trees of shape `S`**: some tree extractor works
(`specialSoundnessWithExtractor`). The extractor need not be computable, and the property gives no
bound on its running time. -/
def specialSoundness (S : TreeShape roles protocol)
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop) :
    Prop :=
  ∃ E : TreeExtractor roles protocol S StmtIn W WitIn,
    specialSoundnessWithExtractor roles S relIn validOutput E

/-- **`k`-special soundness with the extractor `E`**: special soundness for trees with `k n`
pairwise distinct challenges at each challenge node `n` (`TreeShape.threshold k`). The
`(k₁, …, k_μ)`-special soundness of the literature is the case where `k n` is positive, at most
the number of challenges at `n`, and depends only on the round of `n`. Outside that range the
property degenerates (see the module docstring). -/
abbrev kSpecialSoundnessWithExtractor (k : ChallengeNode roles protocol → ℕ)
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (E : TreeExtractor roles protocol (TreeShape.threshold k) StmtIn W WitIn) : Prop :=
  specialSoundnessWithExtractor roles (TreeShape.threshold k) relIn validOutput E

end Definitions

/-- **Special soundness of a plain verifier** with the extractor `E`, for trees of shape `S`,
from the input relation `inputRelation` to the output relation `outputRelation`. A leaf value
`w` is valid at the transcript `tr` when the verifier may accept `tr` (`V.validAcceptance`) with
an output statement `t` such that `(t, w)` is in `outputRelation`, as in
`Verifier.rbrKnowledgeSoundnessUsing`. -/
abbrev Verifier.specialSoundnessWithExtractor {ι : Type} {ambient : OracleSpec ι}
    {protocol : ProtocolSpec} {StmtIn StmtOut WitIn WitOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
    (S : TreeShape plainRoles protocol)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × WitOut))
    (E : TreeExtractor plainRoles protocol S StmtIn (fun _ _ => WitOut) (fun _ => WitIn)) :
    Prop :=
  Interactive.specialSoundnessWithExtractor plainRoles S
    (fun stmt w => (stmt, w) ∈ inputRelation)
    (fun stmt tr w => V.validAcceptance world stmt tr {t | (t, w) ∈ outputRelation}) E

/-- **Special soundness of an oracle verifier** with the extractor `E`, for trees of full oracle
transcripts of shape `S`, from the input relation `inputRelation` to the output relation
`outputRelation`. A leaf value `w` is valid at the transcript `tr` when the decision of `V`
accepts `tr` (`V.validAcceptance`) with an output `t` such that `(t, w)` is in
`outputRelation`. -/
abbrev OracleVerifier.specialSoundnessWithExtractor {protocol : OracleProtocolSpec}
    {StmtIn StmtOut WitIn WitOut : Type} {inputOracles outputOracles : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (S : TreeShape oracleRoles protocol)
    (inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn))
    (outputRelation : Set (OracleVerifier.Output StmtOut outputOracles × WitOut))
    (E : TreeExtractor oracleRoles protocol S (StmtIn × inputOracles.Data) (fun _ _ => WitOut)
      (fun _ => WitIn)) : Prop :=
  Interactive.specialSoundnessWithExtractor oracleRoles S
    (fun stmt w => (stmt, w) ∈ inputRelation)
    (fun stmt tr w => V.validAcceptance stmt tr {t | (t, w) ∈ outputRelation}) E

/-! ### Basic facts -/

section Facts

variable {roles} {protocol : FreeM P Unit} {StmtIn : Type}
  {W : StmtIn → Generic.Transcript roles protocol → Type} {WitIn : StmtIn → Type}
  {S : TreeShape roles protocol} {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
  {E : TreeExtractor roles protocol S StmtIn W WitIn}

/-- **An infeasible shape makes special soundness trivial.** If no tree conforms to `S`, every
extractor satisfies the definition for every relation. -/
theorem specialSoundnessWithExtractor_of_forall_not_conforms
    (h : ∀ stmt (tree : TranscriptTree roles protocol S (W stmt)), ¬ tree.Conforms) :
    specialSoundnessWithExtractor roles S relIn validOutput E :=
  fun stmt tree hconf _ => (h stmt tree hconf).elim

/-- A named extractor witnesses special soundness. -/
theorem specialSoundness_of_withExtractor
    (h : specialSoundnessWithExtractor roles S relIn validOutput E) :
    specialSoundness roles S relIn validOutput :=
  ⟨E, h⟩

/-- Special soundness into an input relation gives special soundness into every weaker input
relation. -/
theorem specialSoundnessWithExtractor.weakenInput
    {relIn' : (stmt : StmtIn) → WitIn stmt → Prop} (hrel : ∀ stmt w, relIn stmt w → relIn' stmt w)
    (h : specialSoundnessWithExtractor roles S relIn validOutput E) :
    specialSoundnessWithExtractor roles S relIn' validOutput E :=
  fun stmt tree hconf hacc => hrel stmt _ (h stmt tree hconf hacc)

/-- Special soundness from a set of valid output witnesses gives special soundness from every
smaller set. -/
theorem specialSoundnessWithExtractor.restrictOutput
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    (hout : ∀ stmt tr w, validOutput' stmt tr w → validOutput stmt tr w)
    (h : specialSoundnessWithExtractor roles S relIn validOutput E) :
    specialSoundnessWithExtractor roles S relIn validOutput' E :=
  fun stmt tree hconf hacc => h stmt tree hconf (hacc.imp (hout stmt))

/-- **Special soundness along statement and witness maps** (`TreeExtractor.comap`). If `input`
sends valid witnesses for `f x` to valid witnesses for `x`, and `output` sends valid output
witnesses for `x` to valid output witnesses for `f x`, the mapped extractor works. -/
theorem specialSoundnessWithExtractor.comap {StmtIn' : Type}
    {W' : StmtIn' → Generic.Transcript roles protocol → Type} {WitIn' : StmtIn' → Type}
    {relIn' : (x : StmtIn') → WitIn' x → Prop}
    {validOutput' : (x : StmtIn') → (tr : Generic.Transcript roles protocol) → W' x tr → Prop}
    (f : StmtIn' → StmtIn) (input : ∀ x, WitIn (f x) → WitIn' x)
    (output : ∀ x tr, W' x tr → W (f x) tr)
    (hin : ∀ x w, relIn (f x) w → relIn' x (input x w))
    (hout : ∀ x tr w, validOutput' x tr w → validOutput (f x) tr (output x tr w))
    (h : specialSoundnessWithExtractor roles S relIn validOutput E) :
    specialSoundnessWithExtractor roles S relIn' validOutput' (E.comap f input output) :=
  fun x tree hconf hacc => hin x _ (h (f x) (tree.map (output x))
    ((TranscriptTree.conforms_map _ tree).mpr hconf)
    ((TranscriptTree.allLeaves_map _ _ tree).mpr (hacc.imp (hout x))))

/-- **Special soundness after a witness map** (`TreeExtractor.mapInput`). With `g := fun _ => some`
it gives the `Option`-valued form of an extractor, for the relation
`fun stmt o => ∃ w, o = some w ∧ relIn stmt w`. -/
theorem specialSoundnessWithExtractor.mapInput {WitIn' : StmtIn → Type}
    {relIn' : (stmt : StmtIn) → WitIn' stmt → Prop} (g : ∀ stmt, WitIn stmt → WitIn' stmt)
    (hrel : ∀ stmt w, relIn stmt w → relIn' stmt (g stmt w))
    (h : specialSoundnessWithExtractor roles S relIn validOutput E) :
    specialSoundnessWithExtractor roles S relIn' validOutput (E.mapInput g) :=
  fun stmt tree hconf hacc => hrel stmt _ (h stmt tree hconf hacc)

/-- **A condition on the statement that every valid output implies.** If every valid output
under `validOutput'` certifies `gate stmt` and is valid under `validOutput`, the extractor also
certifies `gate stmt`. The shape must have `HasLeaf`, so that the tree has a leaf to read the
condition from. -/
theorem specialSoundnessWithExtractor.condition (hS : S.HasLeaf) (gate : StmtIn → Prop)
    {validOutput' : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    (hout : ∀ stmt tr w, validOutput' stmt tr w → gate stmt ∧ validOutput stmt tr w)
    (h : specialSoundnessWithExtractor roles S relIn validOutput E) :
    specialSoundnessWithExtractor roles S (fun stmt w => gate stmt ∧ relIn stmt w)
      validOutput' E := by
  intro stmt tree hconf hacc
  obtain ⟨⟨tr, w⟩, -, hw⟩ := TranscriptTree.exists_leaf_of_allLeaves hS tree hacc
  exact ⟨(hout stmt tr w hw).1, h stmt tree hconf (hacc.imp fun tr w hw => (hout stmt tr w hw).2)⟩

/-- **Special soundness for the path shape is extraction from one transcript**: from every
accepting transcript with a valid output witness, the extractor applied to the tree of that one
transcript returns a valid input witness. -/
theorem specialSoundnessWithExtractor_path_iff
    {E : TreeExtractor roles protocol TreeShape.path StmtIn W WitIn} :
    specialSoundnessWithExtractor roles TreeShape.path relIn validOutput E ↔
      ∀ stmt tr w, validOutput stmt tr w →
        relIn stmt (E stmt (TranscriptTree.ofTranscript tr w)) := by
  constructor
  · intro h stmt tr w hw
    exact h stmt _ (TranscriptTree.conforms_ofTranscript_path tr w)
      ((TranscriptTree.allLeaves_ofTranscript_path _ tr w).mpr hw)
  · intro h stmt tree _ hacc
    rw [← (TranscriptTree.pathEquiv _).symm_apply_apply tree] at hacc ⊢
    exact h stmt _ _ ((TranscriptTree.allLeaves_ofTranscript_path _ _ _).mp hacc)

end Facts

end Interactive
