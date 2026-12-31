/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann
-/
module

public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.BlockStructure

/-!
  # Coordinate-Wise Special Soundness (CWSS) — the notion

  This file defines **coordinate-wise special soundness** for (oracle) reductions, following
  [FMN24] (*Lattice-Based Polynomial Commitments*, who introduce the notion) and [NOZ26] (*Hachi*,
  Definition 3, the multi-round form we target). FMN24 numbering refers to the checked ePrint
  2023/846, Definitions 2.29–2.30.

  Coordinate-wise special soundness generalizes `k`-special soundness. In `k`-special soundness one
  extracts a witness from a tree of accepting transcripts in which, at each challenge round, there
  are `k` children with pairwise distinct challenges. In coordinate-wise special soundness the
  challenge of round `i` is a *vector* `Sᵢ^{ℓᵢ}`, and the children challenges form a structured set
  `SS(Sᵢ, ℓᵢ, kᵢ)`: a "central" challenge vector together with, for every coordinate, `kᵢ-1` sibling
  vectors that differ from the central one *only in that coordinate*. The arity at round `i` is
  therefore `ℓᵢ·(kᵢ-1)+1`.

  ## What is defined here

  `ArkLib/Security/CoordinateWise/Combinatorics.lean` defines the combinatorics of `SS(S, ℓ, k)`
  (`CoordEq`, `IsSpecialSoundFamily`). `Homogeneous.lean` defines `CWSSStructure` and its shape
  `CWSSStructure.toShape`. The structure records intrinsically valid per-round coordinate
  decompositions `Challenge i ≃ Sᵢ^{ℓᵢ}` and soundness parameters `kᵢ`.
  This file defines the predicates for a structure with a layout per round
  (`BlockCWSSStructure`, `BlockStructure.lean`). A homogeneous
  structure `D` enters as `D.toBlock`, with the bridges
  `Verifier.coordinateWiseSpecialSound_toBlock_iff` and its siblings.

  1. `Verifier.coordinateWiseSpecialSoundWith` / `Verifier.coordinateWiseSpecialSound`: a tree-based
     extractor turns any structured accepting tree, together with a valid witnessing of its leaves
     (`ChallengeTree.LeafWitnesses.IsValid`), into a valid input witness — the IOR form of [NOZ26]
     Def. 3, named and existentially closed.
  2. `Verifier.coordinateWiseSpecialSoundWithEscape`: the escape-threaded variant, for reductions
     whose extraction may instead break a cryptographic assumption. The escape is an event on
     `(stmtIn, tree)` (`ChallengeTree.EscapeEvent`) entering as a disjunct of the conclusion, so
     relations and extractors stay plain and plain certificates lift losslessly
     (`coordinateWiseSpecialSoundWith.withEscape`).

  Every notion here is its generic counterpart in `Security.TranscriptTree` at the shape
  `D.toShape`, so the generic theory — the shape transports, the classical closer, the composition
  theorems — applies at the CWSS shape with no separate proof.

  Plain `(k)`-special soundness is the `ℓᵢ = 1` case (`Verifier.specialSound` in
  `Security.SpecialSoundness`).

  ## References

  `IsSpecialSoundFamily` renders `SS(S, ℓ, k)` from [FMN24] §2.9, used in Definitions 2.29–2.30,
  and [NOZ26] §2.3. `Verifier.coordinateWiseSpecialSound` is the multi-round form of [NOZ26]
  Definition 3 / [FMN24] Definition 2.30, expressed through ArkLib's tree-special-soundness API.

  * [Fenzi, G., Moghaddas, H., and Nguyen, N. K., *Lattice-Based Polynomial Commitments: Towards
      Asymptotic and Concrete Efficiency*][FMN24]
  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal

/-! ## The coordinate-wise special-soundness predicate

`Verifier.treeSpecialSoundWith` and its escape twin at the CWSS shape `D.toShape`. Every declaration
below is that instance, so the generic theory applies at the CWSS shape and nothing here carries a
proof of its own. -/

namespace Verifier

open ProtocolSpec ProtocolSpec.ChallengeTree

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  [∀ i, SampleableType (pSpec.Challenge i)]
  {σ : Type} (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- A named tree-based extractor `Ext` **witnesses coordinate-wise special soundness** of a
  verifier: `Verifier.treeSpecialSoundWith` at the CWSS shape `D.toShape`. On every `D`-structured
  accepting tree and every valid leaf witnessing of it, `Ext` succeeds with a `relIn`-witness.

  This named form is the content-bearing statement (see `Verifier.treeSpecialSoundWith`); its
  existential closure is `Verifier.coordinateWiseSpecialSound`. Advertised protocol theorems should
  state this form at the protocol's actual extractor; the `CoordinateWise` packages carry the
  extractor as a field and their `isCWSS` certificate is this form at it. -/
def coordinateWiseSpecialSoundWith (D : BlockCWSSStructure pSpec)
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (Ext : Extractor.TreeBased StmtIn WitIn WitOut pSpec D.toShape.arity) : Prop :=
  treeSpecialSoundWith init impl D.toShape relIn relOut verifier Ext

/-- Coordinate-wise special soundness for the tree shape induced by `D`, with input relation
`relIn` and output relation `relOut`. Acceptance is represented by the output relation's language.
At `D = (CWSSStructure.ofSpecialSound k hk).toBlock` it is ordinary `k`-special soundness
(`Verifier.coordinateWiseSpecialSound_ofSpecialSound_iff`).

This form quantifies existentially over an extractor; `coordinateWiseSpecialSoundWith` retains
its identity. Neither form bounds extraction time. Use the escape variants when the conclusion
may instead establish a `ChallengeTree.EscapeEvent`. -/
def coordinateWiseSpecialSound (D : BlockCWSSStructure pSpec)
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec) : Prop :=
  verifier.treeSpecialSound init impl D.toShape relIn relOut

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- The existential notion is definitionally the existential closure of the named one. -/
theorem coordinateWiseSpecialSound_iff_exists (D : BlockCWSSStructure pSpec)
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec) :
    verifier.coordinateWiseSpecialSound init impl D relIn relOut ↔
      ∃ Ext, coordinateWiseSpecialSoundWith init impl D relIn relOut verifier Ext := Iff.rfl

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- Forget the name of the extractor. -/
theorem coordinateWiseSpecialSoundWith.toCWSS {D : BlockCWSSStructure pSpec}
    {relIn : Set (StmtIn × WitIn)} {relOut : Set (StmtOut × WitOut)}
    {verifier : Verifier oSpec StmtIn StmtOut pSpec}
    {Ext : Extractor.TreeBased StmtIn WitIn WitOut pSpec D.toShape.arity}
    (h : coordinateWiseSpecialSoundWith init impl D relIn relOut verifier Ext) :
    verifier.coordinateWiseSpecialSound init impl D relIn relOut := ⟨Ext, h⟩

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- **The unconditioned reading of a CWSS certificate**: `treeSpecialSoundWith`'s closer at the CWSS
  shape. Closing the named extractor with the canonical witnessing
  (`ChallengeTree.canonWitnesses`) drops the validity premise, at the cost of `[Inhabited WitIn]`
  and nothing else. -/
theorem coordinateWiseSpecialSoundWith.mem_relIn_of_isAccepting [Inhabited WitIn]
    {D : BlockCWSSStructure pSpec}
    {relIn : Set (StmtIn × WitIn)} {relOut : Set (StmtOut × WitOut)}
    {verifier : Verifier oSpec StmtIn StmtOut pSpec}
    {Ext : Extractor.TreeBased StmtIn WitIn WitOut pSpec D.toShape.arity}
    (h : coordinateWiseSpecialSoundWith init impl D relIn relOut verifier Ext) (stmtIn : StmtIn)
    (tree : ChallengeTree pSpec D.toShape.arity 0)
    (hstr : tree.IsStructured D.toShape)
    (hacc : tree.IsAccepting init impl verifier stmtIn relOut.language) :
    (stmtIn, (Ext stmtIn tree
      (ChallengeTree.canonWitnesses init impl verifier relOut stmtIn)).getD default) ∈ relIn :=
  treeSpecialSoundWith.mem_relIn_of_isAccepting init impl h stmtIn tree hstr hacc

/-! ### Escape-threaded CWSS

The CWSS-shaped instances of `Verifier.treeSpecialSoundWithEscape`: the conclusion is
`esc stmtIn tree ∨ extraction succeeds on every valid witnessing`, where `esc` is a trusted escape
event on `(stmtIn, tree)` (contract: `ChallengeTree.EscapeEvent`). -/

/-- **Escape-threaded CWSS, named form**: `Verifier.treeSpecialSoundWithEscape` at the CWSS shape
  `D.toShape`, i.e. on every structured accepting tree either the tree exhibits the escape event
  `esc` (a trusted spec — `ChallengeTree.EscapeEvent`) or `Ext` produces a `relIn`-witness from
  every valid leaf witnessing. -/
def coordinateWiseSpecialSoundWithEscape (D : BlockCWSSStructure pSpec)
    (esc : ChallengeTree.EscapeEvent StmtIn pSpec D.toShape.arity)
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (Ext : Extractor.TreeBased StmtIn WitIn WitOut pSpec D.toShape.arity) : Prop :=
  treeSpecialSoundWithEscape init impl D.toShape esc relIn relOut verifier Ext

/-- Existential closure of `coordinateWiseSpecialSoundWithEscape`. The named form is preferred in
  advertised statements, since a composed chain then exposes a runnable end-to-end extractor.

  **This form has no consumer, by design** — see `Verifier.treeSpecialSoundEscape`. It is not
  "kept for plumbing": every escape append now names its right factor's extractor, and reverting
  one to this form would break the runnable composed chain. -/
def coordinateWiseSpecialSoundEscape (D : BlockCWSSStructure pSpec)
    (esc : ChallengeTree.EscapeEvent StmtIn pSpec D.toShape.arity)
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec) : Prop :=
  treeSpecialSoundEscape init impl D.toShape esc relIn relOut verifier

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- Forget the name of the extractor (escape-threaded). -/
theorem coordinateWiseSpecialSoundWithEscape.toEscape {D : BlockCWSSStructure pSpec}
    {esc : ChallengeTree.EscapeEvent StmtIn pSpec D.toShape.arity}
    {relIn : Set (StmtIn × WitIn)} {relOut : Set (StmtOut × WitOut)}
    {verifier : Verifier oSpec StmtIn StmtOut pSpec}
    {Ext : Extractor.TreeBased StmtIn WitIn WitOut pSpec D.toShape.arity}
    (h : coordinateWiseSpecialSoundWithEscape init impl D esc relIn relOut verifier Ext) :
    coordinateWiseSpecialSoundEscape init impl D esc relIn relOut verifier := ⟨Ext, h⟩

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- **The unconditioned reading of an escape-threaded CWSS certificate**, the closer for the notion
  every Hachi link actually carries: on a structured accepting tree, either the escape event fires
  or the recovered witness is in `relIn`, with no witnessing premise in the statement.

  The escape disjunct is untouched by the closing, which is exactly what the quantifier order of
  `Verifier.treeSpecialSoundWithEscape` buys. See
  `Verifier.treeSpecialSoundWithEscape.escape_or_mem_relIn_of_isAccepting` for what this reading
  does and does not say: it recovers the *non-algorithmic* statement, as a migration receipt, and
  the `∀ o valid` form remains the stronger one. -/
theorem coordinateWiseSpecialSoundWithEscape.escape_or_mem_relIn_of_isAccepting [Inhabited WitIn]
    {D : BlockCWSSStructure pSpec}
    {esc : ChallengeTree.EscapeEvent StmtIn pSpec D.toShape.arity}
    {relIn : Set (StmtIn × WitIn)} {relOut : Set (StmtOut × WitOut)}
    {verifier : Verifier oSpec StmtIn StmtOut pSpec}
    {Ext : Extractor.TreeBased StmtIn WitIn WitOut pSpec D.toShape.arity}
    (h : coordinateWiseSpecialSoundWithEscape init impl D esc relIn relOut verifier Ext)
    (stmtIn : StmtIn) (tree : ChallengeTree pSpec D.toShape.arity 0)
    (hstr : tree.IsStructured D.toShape)
    (hacc : tree.IsAccepting init impl verifier stmtIn relOut.language) :
    esc stmtIn tree ∨
      (stmtIn, (Ext stmtIn tree
        (ChallengeTree.canonWitnesses init impl verifier relOut stmtIn)).getD default) ∈ relIn :=
  treeSpecialSoundWithEscape.escape_or_mem_relIn_of_isAccepting init impl h stmtIn tree hstr hacc

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- **Lossless escape lift at the CWSS shape** (the entry point for the packages' kind lifts): a
  plain CWSS certificate holds at any escape event, via the right disjunct. -/
theorem coordinateWiseSpecialSoundWith.withEscape {D : BlockCWSSStructure pSpec}
    (esc : ChallengeTree.EscapeEvent StmtIn pSpec D.toShape.arity)
    {relIn : Set (StmtIn × WitIn)} {relOut : Set (StmtOut × WitOut)}
    {verifier : Verifier oSpec StmtIn StmtOut pSpec}
    {Ext : Extractor.TreeBased StmtIn WitIn WitOut pSpec D.toShape.arity}
    (h : coordinateWiseSpecialSoundWith init impl D relIn relOut verifier Ext) :
    coordinateWiseSpecialSoundWithEscape init impl D esc relIn relOut verifier Ext :=
  treeSpecialSoundWith.withEscape init impl esc h

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- At the never-firing event escape-threaded CWSS is plain CWSS. -/
theorem coordinateWiseSpecialSoundWithEscape_false_iff (D : BlockCWSSStructure pSpec)
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (Ext : Extractor.TreeBased StmtIn WitIn WitOut pSpec D.toShape.arity) :
    coordinateWiseSpecialSoundWithEscape init impl D (fun _ _ => False) relIn relOut verifier Ext ↔
      coordinateWiseSpecialSoundWith init impl D relIn relOut verifier Ext :=
  treeSpecialSoundWithEscape_false_iff init impl _ relIn relOut verifier Ext

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- Escape events are monotone at the CWSS shape. -/
theorem coordinateWiseSpecialSoundWithEscape.mono {D : BlockCWSSStructure pSpec}
    {esc esc' : ChallengeTree.EscapeEvent StmtIn pSpec D.toShape.arity}
    (hmono : ∀ s t, esc s t → esc' s t)
    {relIn : Set (StmtIn × WitIn)} {relOut : Set (StmtOut × WitOut)}
    {verifier : Verifier oSpec StmtIn StmtOut pSpec}
    {Ext : Extractor.TreeBased StmtIn WitIn WitOut pSpec D.toShape.arity}
    (h : coordinateWiseSpecialSoundWithEscape init impl D esc relIn relOut verifier Ext) :
    coordinateWiseSpecialSoundWithEscape init impl D esc' relIn relOut verifier Ext :=
  treeSpecialSoundWithEscape.mono init impl hmono h

end Verifier

namespace OracleVerifier

open ProtocolSpec

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type}
  {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type} [∀ i, OracleInterface (OStmtIn i)]
  {ιₛₒ : Type} {OStmtOut : ιₛₒ → Type} [∀ i, OracleInterface (OStmtOut i)]
  {n : ℕ} {pSpec : ProtocolSpec n} [∀ i, SampleableType (pSpec.Challenge i)]
  [∀ i, OracleInterface (pSpec.Message i)]
  {σ : Type} (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-! ## The oracle-level predicate

As at the non-oracle level, each notion is the underlying verifier's on the combined (oracle +
non-oracle) statements; the challenge structure `D` is unchanged, since an oracle verifier's
challenges are the same. -/

/-- A named tree-based extractor witnesses coordinate-wise special soundness of an oracle reduction:
  `Verifier.coordinateWiseSpecialSoundWith` of the underlying non-oracle verifier on the combined
  (oracle + non-oracle) statements. The named form is the content-bearing statement (see
  `Verifier.treeSpecialSoundWith`). -/
def coordinateWiseSpecialSoundWith (D : BlockCWSSStructure pSpec)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut))
    (verifier : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (Ext : Extractor.TreeBased (StmtIn × ∀ i, OStmtIn i) WitIn WitOut pSpec
      D.toShape.arity) : Prop :=
  Verifier.coordinateWiseSpecialSoundWith init impl D relIn relOut verifier.toVerifier Ext

/-- Coordinate-wise special soundness of an oracle reduction, defined (as for round-by-round
  notions) via the underlying non-oracle verifier on the combined (oracle + non-oracle) statements.

  As at the non-oracle level, the extractor is existential, so prefer
  `coordinateWiseSpecialSoundWith` at a named extractor for advertised statements. -/
def coordinateWiseSpecialSound (D : BlockCWSSStructure pSpec)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut))
    (verifier : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec) : Prop :=
  verifier.toVerifier.coordinateWiseSpecialSound init impl D relIn relOut

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- Forget the name of the extractor (oracle level). -/
theorem coordinateWiseSpecialSoundWith.toCWSS {D : BlockCWSSStructure pSpec}
    {relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn)}
    {relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut)}
    {verifier : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec}
    {Ext : Extractor.TreeBased (StmtIn × ∀ i, OStmtIn i) WitIn WitOut pSpec
      D.toShape.arity}
    (h : coordinateWiseSpecialSoundWith init impl D relIn relOut verifier Ext) :
    verifier.coordinateWiseSpecialSound init impl D relIn relOut := ⟨Ext, h⟩

/-- Escape-threaded CWSS of an oracle reduction, **named form**: the non-oracle escape notion of the
  underlying verifier on the combined (oracle + non-oracle) statements. The escape event is indexed
  by the combined input statement, so it may read the oracle statements. -/
def coordinateWiseSpecialSoundWithEscape (D : BlockCWSSStructure pSpec)
    (esc : ChallengeTree.EscapeEvent (StmtIn × ∀ i, OStmtIn i) pSpec
      D.toShape.arity)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut))
    (verifier : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (Ext : Extractor.TreeBased (StmtIn × ∀ i, OStmtIn i) WitIn WitOut pSpec
      D.toShape.arity) : Prop :=
  Verifier.coordinateWiseSpecialSoundWithEscape init impl D esc relIn relOut verifier.toVerifier Ext

/-- Existential closure of the oracle-level escape-threaded CWSS. Like its non-oracle counterpart
  `Verifier.coordinateWiseSpecialSoundEscape`, this has **no consumer by design**; prefer the named
  form in advertised statements. -/
def coordinateWiseSpecialSoundEscape (D : BlockCWSSStructure pSpec)
    (esc : ChallengeTree.EscapeEvent (StmtIn × ∀ i, OStmtIn i) pSpec
      D.toShape.arity)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut))
    (verifier : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec) : Prop :=
  Verifier.coordinateWiseSpecialSoundEscape init impl D esc relIn relOut verifier.toVerifier

omit [∀ i, SampleableType (pSpec.Challenge i)] in
/-- Forget the name of the extractor (oracle level, escape-threaded). -/
theorem coordinateWiseSpecialSoundWithEscape.toEscape {D : BlockCWSSStructure pSpec}
    {esc : ChallengeTree.EscapeEvent (StmtIn × ∀ i, OStmtIn i) pSpec
      D.toShape.arity}
    {relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn)}
    {relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut)}
    {verifier : OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec}
    {Ext : Extractor.TreeBased (StmtIn × ∀ i, OStmtIn i) WitIn WitOut pSpec
      D.toShape.arity}
    (h : coordinateWiseSpecialSoundWithEscape init impl D esc relIn relOut verifier Ext) :
    coordinateWiseSpecialSoundEscape init impl D esc relIn relOut verifier := ⟨Ext, h⟩

end OracleVerifier

/-! ## Homogeneous structures as structures with layouts

A homogeneous structure enters the predicates through `CWSSStructure.toBlock`, whose shape is its
own shape (`CWSSStructure.toBlock_toShape`): at `D.toBlock` the predicates are tree special
soundness at `D.toShape`. -/

variable {n : ℕ}

namespace Verifier

variable {ι : Type} {oSpec : OracleSpec ι}
  {StmtIn WitIn StmtOut WitOut : Type} {pSpec : ProtocolSpec n}
  {σ : Type} (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- Coordinate-wise special soundness at `D.toBlock` is tree special soundness at the shape of the
homogeneous structure `D`. -/
theorem coordinateWiseSpecialSound_toBlock_iff (D : CWSSStructure pSpec)
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec) :
    verifier.coordinateWiseSpecialSound init impl D.toBlock relIn relOut ↔
      verifier.treeSpecialSound init impl D.toShape relIn relOut := by
  rw [coordinateWiseSpecialSound, CWSSStructure.toBlock_toShape]

/-- Coordinate-wise special soundness with a named extractor at `D.toBlock` is tree special
soundness with that extractor at the shape of the homogeneous structure `D`. The two arities are
the same, so the extractor has one type. -/
theorem coordinateWiseSpecialSoundWith_toBlock_iff (D : CWSSStructure pSpec)
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (Ext : Extractor.TreeBased StmtIn WitIn WitOut pSpec D.arity) :
    coordinateWiseSpecialSoundWith init impl D.toBlock relIn relOut verifier Ext ↔
      treeSpecialSoundWith init impl D.toShape relIn relOut verifier Ext :=
  ⟨fun h => treeSpecialSoundWith_congr init impl (CWSSStructure.toBlock_toShape D) HEq.rfl h,
    fun h => treeSpecialSoundWith_congr init impl (CWSSStructure.toBlock_toShape D).symm HEq.rfl h⟩

/-- The escape-threaded form of `coordinateWiseSpecialSoundWith_toBlock_iff`. -/
theorem coordinateWiseSpecialSoundWithEscape_toBlock_iff (D : CWSSStructure pSpec)
    (esc : ChallengeTree.EscapeEvent StmtIn pSpec D.arity)
    (relIn : Set (StmtIn × WitIn)) (relOut : Set (StmtOut × WitOut))
    (verifier : Verifier oSpec StmtIn StmtOut pSpec)
    (Ext : Extractor.TreeBased StmtIn WitIn WitOut pSpec D.arity) :
    coordinateWiseSpecialSoundWithEscape init impl D.toBlock esc relIn relOut verifier Ext ↔
      treeSpecialSoundWithEscape init impl D.toShape esc relIn relOut verifier Ext :=
  ⟨fun h => treeSpecialSoundWithEscape_congr init impl (CWSSStructure.toBlock_toShape D) HEq.rfl
      HEq.rfl h,
    fun h => treeSpecialSoundWithEscape_congr init impl (CWSSStructure.toBlock_toShape D).symm
      HEq.rfl HEq.rfl h⟩

end Verifier
