/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Prefix
public import ArkLib.Interactive.Security.Soundness

/-!
# Round-by-round knowledge soundness

Round-by-round knowledge soundness is a property of the verifier: some knowledge state
function, with backward extraction maps, meets the conditions below. It is the knowledge version
of `RoundByRound/Soundness.lean`: the state carries a witness, and extraction runs backwards from
the end of the transcript, one move at a time.

[BCFW25] states it for interactive oracle reductions from `R` to `R'`, with a proximity bound `δ`
(Definitions 4.1 and 4.2). In paraphrase, for the distance-preserving case:
```text
Definition 4.1. A knowledge state function KState_δ(x, τ, w), for each δ, satisfies:
  1. KState_δ(x, ∅, w) = 1 iff w is a witness for x in R, up to distance δ.
  2. If KState_δ(x, τ, w) = 0 where the prover moves, KState_δ(x, τ ‖ π, w) = 0 for every π.
  3. For a full transcript τ, KState_δ(x, τ, w) = 1 iff V accepts τ with an output x'
     for which w is a witness in R', up to distance δ.
Definition 4.2. There are one KState and one deterministic extractor E, running in time et_i,
such that for every δ, input x, round i and partial transcript τ where the verifier moves,
  Pr_ρ[ ∃ w : KState_δ(x, τ ‖ ρ, w) = 1 and KState_δ(x, τ, E(x, τ ‖ ρ, w)) = 0 ]  ≤  ε_i(x, δ).
```
A valid output therefore yields a valid input witness unless some challenge was bad.

## From the paper to the Lean definition

* **`KnowledgeStateFunction`** holds the state and the backward maps:
  * `Witness stmt sp history` is the type of intermediate witnesses at a partial transcript, and
    `toFun` is `KState`.
  * `extractStep` is the extractor `E`, from a witness after one move to a witness before it.
    `extractLeaf` maps an output witness to a leaf witness, and `extractRoot` maps a root witness
    to an input witness.
  * `emptyTranscript` is the "only if" half of condition 1, for admissible inputs: a true root state
    extracts a valid input witness.
  * `proverMove` is condition 2, read forwards: a true state after a prover move is true before it,
    at the witness that `extractStep` gives.
  * `fullTranscript` is the "if" half of condition 3, through `extractLeaf`: a valid output witness
    `w`
    makes the leaf state true at `extractLeaf w`. The output witness and the leaf witness may
    have different types. The state is applied to `extractLeaf w`, not to `w`.
* **`rbrKnowledgeSoundness`** asks for one such function with the bound of Definition 4.2 at
  every receiver cursor, for every admissible input. As in Definition 4.2, the existential over
  the later witness is inside the event on the challenge.
* **Draws.** The challenge at a cursor is drawn by `draw : PrefixDraw`, which may read the
  history before it, and the error `ε sp h history` may depend on the history too. The
  `OfNodes` forms are the special case where both depend only on the challenge node. The papers
  draw uniform challenges. The definition here holds relative to the given `draw`, and the
  uniform case is the one to compare with the papers.
* **Acceptance.** `Verifier.rbrKnowledgeSoundness` takes the valid-output event of condition 3
  to be `validAcceptance` (`Security/Soundness.lean`) with the output relation `relOut`.

`RoundByRound/Extraction.lean` runs the backward maps along a transcript (`extractAlong`) and
names the bad challenges. Its `LocallyBounded` is the bound of Definition 4.2 for one chosen
state function, and `rbrKnowledgeSoundness_iff_exists_locallyBounded` shows that
`rbrKnowledgeSoundness` is the existence of a locally bounded one.

## Oracle verifiers

`OracleVerifier.rbrKnowledgeSoundness` lets the challenge draw read only the verifier's view of
the history (`PrefixDraw.ofView`), in which each oracle message is a marker. The state function,
its witnesses and maps, and the error still read the full history. A public-coin reading also
needs every draw to be a fresh uniform sample. No definition here assumes that.

## Differences from the papers

* **Endpoints.** The papers state conditions 1 and 3 as equivalences on one witness type. Here
  `emptyTranscript` and `fullTranscript` are the single directions that extraction uses, and they
  pass through the
  maps `extractRoot` and `extractLeaf` between separate witness types.
* **The proximity bound.** The definition has no `δ`. A family of relations indexed by `δ` gives
  one instance per `δ`, and each instance chooses its own state function. This gives a family
  `F_δ`, not the single state function and extractor for every `δ` that Definition 4.2 asks
  for. Putting `δ` into the statement instead gives one function, but then its maps may read
  `δ`. No theorem here relates either encoding to Definition 4.2.
* **The error.** In Definition 4.2 the error `ε_i(x, δ)` may depend on the input. Here the error
  `ε sp h history` depends on the partial transcript but takes no statement (`PrefixError`).
  One bound must therefore hold for every admissible statement.
* **Prover moves.** The step map may change the witness across prover moves as well as across
  challenges. In condition 2 the witness stays the same.
* **Candidate witnesses.** The maps are total. Whenever an output witness exists, extraction
  must produce an input witness, even for an inadmissible input, a rejected transcript or an
  invalid output witness. The witness types therefore hold candidate witnesses and may need a
  dummy value. For example, a protocol with no moves, `Win _ := Empty` and `W _ _ := Unit` has
  no knowledge state function at all, since `extractRoot (extractLeaf ())` would be an element
  of `Empty`. Empty candidate types would need extraction maps that can fail.
* **Extraction time.** The papers bound the extractor's time. The maps here are total functions
  with no time bound; `MeasuredExtraction.lean` attaches stage programs and budgets. [ACFY24]
  (Section 3.1) calls its own variant without a time bound round-by-round soundness.
* **Other sources.** [ABF26] (Appendix A.1) also puts the existential over the later witness
  inside the event on the challenge.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., and Wang, W., *Linear time accumulation
    schemes*][BCFW25]
* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
    Agreement*][ABF26]
* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

universe uA vDraw

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly0)

/-- A knowledge state function: a predicate on intermediate witnesses at every partial
transcript, with maps that carry witnesses backwards from the leaf to the root.

Each witness type may depend on the input statement and on the history so far, oracle messages
included. The output witness type `W stmt tr` may depend on the complete transcript. The
`emptyTranscript`
obligation applies only to admissible inputs. -/
structure KnowledgeStateFunction (s : FreeM P Unit) (S : Type)
    (W : S → Transcript l s → Type) (Win : S → Type) (admissible : S → Prop)
    (relIn : (stmt : S) → Win stmt → Prop)
    (validOutput : (stmt : S) → (tr : Transcript l s) → W stmt tr → Prop) where
  /-- The intermediate witnesses at a partial transcript. -/
  Witness : ∀ (_stmt : S) {t} (sp : Cursor.Spine s t), PartialTranscriptAt l sp → Type
  /-- `State(x, τ, w)`. -/
  toFun : ∀ (stmt : S) {t} (sp : Cursor.Spine s t) (history : PartialTranscriptAt l sp),
    Witness stmt sp history → Prop
  /-- An input witness from a root witness. -/
  extractRoot : ∀ stmt, Witness stmt (.root s) ⟨⟩ → Win stmt
  /-- A witness before a move from a witness after it. -/
  extractStep : ∀ (stmt : S) {a next} (sp : Cursor.Spine s (.liftBind a next))
    (history : PartialTranscriptAt l sp) (x : Move l a),
    Witness stmt (sp.comp (.down (l.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc l sp history x) → Witness stmt sp history
  /-- A leaf witness from an output witness. -/
  extractLeaf : ∀ (stmt : S) (sp : Cursor.Spine s (.pure ⟨⟩)) (history : PartialTranscriptAt l sp),
    W stmt (PartialTranscriptAt.complete l sp history) → Witness stmt sp history
  /-- Empty-transcript condition. A true state extracts a valid input witness. -/
  emptyTranscript : ∀ stmt, admissible stmt → ∀ wit,
    toFun stmt (.root s) ⟨⟩ wit → relIn stmt (extractRoot stmt wit)
  /-- A true state after a prover move is true before it at the extracted witness. -/
  proverMove : ∀ {a next} (sp : Cursor.Spine s (.liftBind a next)) history stmt,
    owner l a = .sender → ∀ x wit,
      toFun stmt (sp.comp (.down (l.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc l sp history x) wit →
      toFun stmt sp history (extractStep stmt sp history x wit)
  /-- Full-transcript condition. A valid output witness gives a true state. -/
  fullTranscript : ∀ (sp : Cursor.Spine s (.pure ⟨⟩)) history stmt wit,
    validOutput stmt (PartialTranscriptAt.complete l sp history) wit →
      toFun stmt sp history (extractLeaf stmt sp history wit)

/-- Round-by-round knowledge soundness for any role assignment `l`. Some knowledge state
function `F` satisfies: for every admissible input, every receiver cursor `sp` and every history
at it, the challenge `x` is bad with probability at most `ε sp h history`. A challenge is bad if
some witness `wit` makes `F` true after `x` while `F` is false before `x` at
`F.extractStep … wit`. -/
def rbrKnowledgeSoundness {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly)
    {S : Type} {Win : S → Type} (s : FreeM P Unit)
    {W : S → Transcript l s → Type} (admissible : S → Prop)
    (relIn : (stmt : S) → Win stmt → Prop)
    (validOutput : (stmt : S) → (tr : Transcript l s) → W stmt tr → Prop)
    (draw : PrefixDraw l ProbComp s) (ε : PrefixError l s) : Prop :=
  ∃ F : KnowledgeStateFunction l s S W Win admissible relIn validOutput,
    ∀ stmt, admissible stmt →
    ∀ (a : P.A) (next : P.B a → FreeM P Unit)
      (sp : Cursor.Spine s (.liftBind a next)) (h : owner l a = .receiver)
      (history : PartialTranscriptAt l sp),
      letI : MeasurableSpace (Move l a) := ⊤
      𝒟[prefixSampleAt l draw sp h history] {x | ∃ wit,
        ¬ F.toFun stmt sp history (F.extractStep stmt sp history x wit) ∧
        F.toFun stmt (sp.comp (.down (l.toFunB a x) (.root _)))
          (PartialTranscriptAt.snoc l sp history x) wit} ≤ ε sp h history

/-- `rbrKnowledgeSoundness` with a draw and an error that depend only on the challenge node,
not on the history. -/
abbrev rbrKnowledgeSoundnessOfNodes {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly)
    {S : Type} {Win : S → Type} (s : FreeM P Unit)
    {W : S → Transcript l s → Type} (admissible : S → Prop)
    (relIn : (stmt : S) → Win stmt → Prop)
    (validOutput : (stmt : S) → (tr : Transcript l s) → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec l s) ProbComp) (ε : ChallengeNode l s → ℝ≥0∞) : Prop :=
  rbrKnowledgeSoundness l s admissible relIn validOutput
    (PrefixDraw.ofNodes l draw) (PrefixError.ofNodes l ε)

/-- Round-by-round knowledge soundness of a plain verifier: `Interactive.rbrKnowledgeSoundness`
for `plainRoles`.

A valid output at a complete transcript `tr` is an output witness `wit : W stmt tr` such that
the verifier may accept `tr` (`V.validAcceptance`) with an output statement `t` satisfying
`relOut stmt tr t wit`. -/
abbrev Verifier.rbrKnowledgeSoundness {ι σ : Type} {S : Type} {Win : S → Type}
    {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}
    {W : S → Transcript plainRoles s → Type} (V : Verifier ambient s S T)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (admissible : S → Prop) (relIn : (stmt : S) → Win stmt → Prop)
    (relOut : (stmt : S) → (tr : Transcript plainRoles s) → T tr.path → W
    stmt tr → Prop)
    (draw : PrefixDraw plainRoles ProbComp s)
    (ε : PrefixError plainRoles s) : Prop :=
  Interactive.rbrKnowledgeSoundness plainRoles s admissible relIn
    (fun stmt tr wit => V.validAcceptance impl stmt tr (fun t => relOut stmt tr t wit)) draw ε

/-- `Verifier.rbrKnowledgeSoundness` with a draw and an error that depend only on the
challenge node. -/
abbrev Verifier.rbrKnowledgeSoundnessOfNodes {ι σ : Type} {S : Type} {Win : S → Type}
    {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}
    {W : S → Transcript plainRoles s → Type} (V : Verifier ambient s S T)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (admissible : S → Prop) (relIn : (stmt : S) → Win stmt → Prop)
    (relOut : (stmt : S) → (tr : Transcript plainRoles s) → T tr.path → W
    stmt tr → Prop)
    (draw : QueryImpl (challengeSpec plainRoles s) ProbComp)
    (ε : ChallengeNode plainRoles s → ℝ≥0∞) : Prop :=
  Verifier.rbrKnowledgeSoundness V impl admissible relIn relOut
    (PrefixDraw.ofNodes plainRoles draw) (PrefixError.ofNodes plainRoles ε)

namespace OracleVerifier
variable {ι σ : Type} {S : Type} {ambient : OracleSpec ι} {s : OracleProtocol}
  {T : Path s → Type} {inputs : OracleBundle}
  {outputs : Path s → OracleBundle}

/-- Round-by-round knowledge soundness of an oracle verifier. The input is a pair `(x, d)` with
the input oracle data. The challenge draw reads only the verifier's view of the history
(`PrefixDraw.ofView`), where each oracle message is a marker. The state function, its maps and
the error read the full history. -/
abbrev rbrKnowledgeSoundness {Win : (S × inputs.Data) → Type}
    {W : (S × inputs.Data) → Transcript oracleRoles s → Type}
    (V : OracleVerifier ambient s S T inputs outputs)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (admissible : S × inputs.Data → Prop) (relIn : (stmt : S × inputs.Data) → Win stmt → Prop)
    (relOut : (stmt : S × inputs.Data) → (tr : Transcript oracleRoles s) →
      OracleVerifier.Output T outputs tr.path → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp s)
    (ε : PrefixError oracleRoles s) : Prop :=
  Interactive.rbrKnowledgeSoundness oracleRoles s admissible relIn
    (fun stmt tr wit => V.validAcceptance impl stmt tr (fun t => relOut stmt tr t wit))
    (PrefixDraw.ofView draw) ε

/-- `OracleVerifier.rbrKnowledgeSoundness` with a draw and an error that depend only on the
challenge node. A node draw reads nothing of the history, so it is also a view draw
(`rbrKnowledgeSoundnessOfNodes_iff`). -/
abbrev rbrKnowledgeSoundnessOfNodes {Win : (S × inputs.Data) → Type}
    {W : (S × inputs.Data) → Transcript oracleRoles s → Type}
    (V : OracleVerifier ambient s S T inputs outputs)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (admissible : S × inputs.Data → Prop) (relIn : (stmt : S × inputs.Data) → Win stmt → Prop)
    (relOut : (stmt : S × inputs.Data) → (tr : Transcript oracleRoles s) →
      OracleVerifier.Output T outputs tr.path → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles s) ProbComp)
    (ε : ChallengeNode oracleRoles s → ℝ≥0∞) : Prop :=
  Interactive.rbrKnowledgeSoundness oracleRoles s admissible relIn
    (fun stmt tr wit => V.validAcceptance impl stmt tr (fun t => relOut stmt tr t wit))
    (PrefixDraw.ofNodes oracleRoles draw) (PrefixError.ofNodes oracleRoles ε)

/-- `OracleVerifier.rbrKnowledgeSoundnessOfNodes` is `OracleVerifier.rbrKnowledgeSoundness` with
the node draw read as a view draw (`PrefixDraw.ofNodesView`). -/
theorem rbrKnowledgeSoundnessOfNodes_iff {Win : (S × inputs.Data) → Type}
    {W : (S × inputs.Data) → Transcript oracleRoles s → Type}
    (V : OracleVerifier ambient s S T inputs outputs)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (admissible : S × inputs.Data → Prop) (relIn : (stmt : S × inputs.Data) → Win stmt → Prop)
    (relOut : (stmt : S × inputs.Data) → (tr : Transcript oracleRoles s) →
      OracleVerifier.Output T outputs tr.path → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles s) ProbComp)
    (ε : ChallengeNode oracleRoles s → ℝ≥0∞) :
    rbrKnowledgeSoundnessOfNodes V impl admissible relIn relOut draw ε ↔
      rbrKnowledgeSoundness V impl admissible relIn relOut
        (PrefixDraw.ofNodesView draw) (PrefixError.ofNodes oracleRoles ε) := by
  rw [rbrKnowledgeSoundness, PrefixDraw.ofView_ofNodesView]

end OracleVerifier

end Interactive
