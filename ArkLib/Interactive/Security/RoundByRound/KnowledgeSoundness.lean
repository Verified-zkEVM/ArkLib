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
  * `Witness stmt pathPrefix history` is the type of intermediate witnesses at a partial
    transcript, and `toFun` is `KState`.
  * `extractStep` is the extractor `E`, from a witness after one move to a witness before it.
    `extractLeaf` maps an output witness to a leaf witness, and `extractRoot` maps a root witness
    to an input witness or fails.
  * `emptyTranscript` is the "only if" half of condition 1. From a true root state, `extractRoot`
    succeeds and returns a valid input witness.
  * `proverMove` is condition 2, read forwards: a true state after a prover move is true before it,
    at the witness that `extractStep` gives.
  * `fullTranscript` is the "if" half of condition 3, through `extractLeaf`: a valid output witness
    `w` makes the leaf state true at `extractLeaf w`. The output witness and the leaf witness may
    have different types. The state is applied to `extractLeaf w`, not to `w`.
* **`rbrKnowledgeSoundness`** asks for one such function with the bound of Definition 4.2 at
  every receiver cursor, for every input. As in Definition 4.2, the existential over
  the later witness is inside the event on the challenge.
* **Draws.** The challenge at a cursor is drawn by `draw : PrefixDraw`, which may read the
  history before it, and the error `ε pathPrefix h history` may depend on the history too. The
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
  pass through the maps `extractRoot` and `extractLeaf` between separate witness types.
* **The proximity bound.** The definition has no `δ`. A family of relations indexed by `δ` gives
  one instance per `δ`, and each instance chooses its own state function. This gives a family
  `F_δ`, not the single state function and extractor for every `δ` that Definition 4.2 asks
  for. Putting `δ` into the statement instead gives one function, but then its maps may read
  `δ`. No theorem here relates either encoding to Definition 4.2.
* **The error.** In Definition 4.2 the error `ε_i(x, δ)` may depend on the input. Here the error
  `ε pathPrefix h history` depends on the partial transcript but takes no statement
  (`PrefixError`). One bound must therefore hold for every statement.
* **Prover moves.** The step map may change the witness across prover moves as well as across
  challenges. In condition 2 the witness stays the same.
* **Candidate witnesses.** The step and leaf maps are total, so the intermediate witness types
  hold candidate witnesses, valid or not. The root map returns `Option (WitIn stmt)` and may fail
  on a false root state. For example, a protocol with no moves, `WitIn _ := Empty`,
  `W _ _ := Unit` and a verifier that always rejects has the knowledge state function whose state
  is always false and whose root map returns `none`.
* **Extraction time.** The papers bound the extractor's time. The maps here are functions with no
  time bound; `MeasuredExtraction.lean` attaches stage programs and budgets. [ACFY24]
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

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

/-- A knowledge state function: a predicate on intermediate witnesses at every partial
transcript, with maps that carry witnesses backwards from the leaf to the root.

Each witness type may depend on the input statement and on the history so far, oracle messages
included. The output witness type `W stmt tr` may depend on the complete transcript. The
empty-transcript condition applies to every input. -/
structure KnowledgeStateFunction (protocol : FreeM P Unit) (StmtIn : Type)
    (W : StmtIn → Generic.Transcript roles protocol → Type) (WitIn : StmtIn → Type)
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
      where
  /-- The intermediate witnesses at a partial transcript. -/
  Witness : ∀ (_stmt : StmtIn) {t} (pathPrefix : Cursor.Spine protocol t), PartialTranscriptAt
    roles pathPrefix → Type
  /-- `State(x, τ, w)`. -/
  toFun : ∀ (stmt : StmtIn) {t} (pathPrefix : Cursor.Spine protocol t)
    (history : PartialTranscriptAt roles pathPrefix),
    Witness stmt pathPrefix history → Prop
  /-- An input witness from a root witness, or `none` if extraction fails. -/
  extractRoot : ∀ stmt, Witness stmt (.root protocol) ⟨⟩ → Option (WitIn stmt)
  /-- A witness before a move from a witness after it. -/
  extractStep : ∀ (stmt : StmtIn) {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
    (history : PartialTranscriptAt roles pathPrefix) (x : Move roles a),
    Witness stmt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history x) → Witness stmt pathPrefix history
  /-- A leaf witness from an output witness. -/
  extractLeaf : ∀ (stmt : StmtIn) (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩))
    (history : PartialTranscriptAt roles pathPrefix),
    W stmt (PartialTranscriptAt.complete roles pathPrefix history) → Witness stmt pathPrefix history
  /-- Empty-transcript condition. From a true root state, extraction succeeds with a valid
  input witness. -/
  emptyTranscript : ∀ stmt wit, toFun stmt (.root protocol) ⟨⟩ wit →
    ∃ w, extractRoot stmt wit = some w ∧ relIn stmt w
  /-- A true state after a prover move is true before it at the extracted witness. -/
  proverMove : ∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next)) history stmt,
    owner roles a = .sender → ∀ x wit,
      toFun stmt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pathPrefix history x) wit →
      toFun stmt pathPrefix history (extractStep stmt pathPrefix history x wit)
  /-- Full-transcript condition. A valid output witness gives a true state. -/
  fullTranscript : ∀ (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩)) history stmt wit,
    validOutput stmt (PartialTranscriptAt.complete roles pathPrefix history) wit →
      toFun stmt pathPrefix history (extractLeaf stmt pathPrefix history wit)

/-- Round-by-round knowledge soundness for any role assignment `l`. Some knowledge state function
`F` satisfies: for every input, every receiver cursor `pathPrefix` and every history at
it, the challenge is bad with probability at most `ε pathPrefix h history`. A challenge is bad
if some witness `wit` makes `F` true after the challenge while `F` is false before it at
`F.extractStep … wit`. -/
def rbrKnowledgeSoundness {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {StmtIn : Type} {WitIn : StmtIn → Type} (protocol : FreeM P Unit)
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (draw : PrefixDraw roles ProbComp protocol) (ε : PrefixError roles protocol) : Prop :=
  ∃ F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput,
    ∀ stmt, ∀ (a : P.A) (next : P.B a → FreeM P Unit)
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
      (history : PartialTranscriptAt roles pathPrefix),
      letI : MeasurableSpace (Move roles a) := ⊤
      𝒟[prefixSampleAt roles draw pathPrefix h history] {challenge | ∃ wit,
        ¬ F.toFun stmt pathPrefix history (F.extractStep stmt pathPrefix history challenge wit) ∧
        F.toFun stmt (pathPrefix.comp (.down (roles.toFunB a challenge) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history challenge) wit} ≤
        ε pathPrefix h history

/-- `rbrKnowledgeSoundness` with a draw and an error that depend only on the challenge node,
not on the history. -/
abbrev rbrKnowledgeSoundnessOfNodes {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {StmtIn : Type} {WitIn : StmtIn → Type} (protocol : FreeM P Unit)
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp) (ε : ChallengeNode roles protocol →
      ℝ≥0∞) : Prop :=
  rbrKnowledgeSoundness roles protocol relIn validOutput
    (PrefixDraw.ofNodes roles draw) (PrefixError.ofNodes roles ε)

/-- Round-by-round knowledge soundness of a plain verifier: `Interactive.rbrKnowledgeSoundness`
for `plainRoles`.

A valid output at a complete transcript `tr` is an output witness `wit : W stmt tr` such that
the verifier may accept `tr` (`V.validAcceptance`) with an output statement `t` satisfying
`relOut stmt tr t wit`. The state type `σ` is nonempty, as for `Verifier.rbrSoundness`. -/
abbrev Verifier.rbrKnowledgeSoundness {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {WitIn : StmtIn → Type}
    {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Path protocol → Type}
    {W : StmtIn → Generic.Transcript plainRoles protocol → Type} (V : Verifier ambient protocol
      StmtIn
      StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn) → (tr : Generic.Transcript plainRoles protocol) → StmtOut tr.path → W
    stmt tr → Prop)
    (draw : PrefixDraw plainRoles ProbComp protocol)
    (ε : PrefixError plainRoles protocol) : Prop :=
  Interactive.rbrKnowledgeSoundness plainRoles protocol relIn
    (fun stmt transcript wit => V.validAcceptance impl stmt transcript
      {stmtOut | relOut stmt transcript stmtOut wit}) draw ε

/-- `Verifier.rbrKnowledgeSoundness` with a draw and an error that depend only on the
challenge node. -/
abbrev Verifier.rbrKnowledgeSoundnessOfNodes {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {WitIn : StmtIn → Type}
    {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Path protocol → Type}
    {W : StmtIn → Generic.Transcript plainRoles protocol → Type} (V : Verifier ambient protocol
      StmtIn
      StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn) → (tr : Generic.Transcript plainRoles protocol) → StmtOut tr.path → W
    stmt tr → Prop)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) : Prop :=
  Verifier.rbrKnowledgeSoundness V impl relIn relOut
    (PrefixDraw.ofNodes plainRoles draw) (PrefixError.ofNodes plainRoles ε)

namespace OracleVerifier
variable {ι σ : Type} {StmtIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}

/-- Round-by-round knowledge soundness of an oracle verifier. The input is a pair `(x, d)` with
the input oracle data. The challenge draw reads only the verifier's view of the history
(`PrefixDraw.ofView`), where each oracle message is a marker. The state function, its maps and
the error read the full history. The state type `σ` is nonempty, as for `Verifier.rbrSoundness`. -/
abbrev rbrKnowledgeSoundness [Nonempty σ] {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → Generic.Transcript oracleRoles protocol → Type}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn × inputOracles.Data)
      → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : Generic.Transcript oracleRoles protocol) →
      OracleVerifier.Output StmtOut outputOracles tr.path → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol)
    (ε : PrefixError oracleRoles protocol) : Prop :=
  Interactive.rbrKnowledgeSoundness oracleRoles protocol relIn
    (fun stmt transcript wit => V.validAcceptance impl stmt transcript
      {stmtOut | relOut stmt transcript stmtOut wit})
    (PrefixDraw.ofView draw) ε

/-- `OracleVerifier.rbrKnowledgeSoundness` with a draw and an error that depend only on the
challenge node. A node draw reads nothing of the history, so it is also a view draw
(`rbrKnowledgeSoundnessOfNodes_iff`). -/
abbrev rbrKnowledgeSoundnessOfNodes [Nonempty σ] {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → Generic.Transcript oracleRoles protocol → Type}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn × inputOracles.Data)
      → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : Generic.Transcript oracleRoles protocol) →
      OracleVerifier.Output StmtOut outputOracles tr.path → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) : Prop :=
  Interactive.rbrKnowledgeSoundness oracleRoles protocol relIn
    (fun stmt transcript wit => V.validAcceptance impl stmt transcript
      {stmtOut | relOut stmt transcript stmtOut wit})
    (PrefixDraw.ofNodes oracleRoles draw) (PrefixError.ofNodes oracleRoles ε)

/-- `OracleVerifier.rbrKnowledgeSoundnessOfNodes` is `OracleVerifier.rbrKnowledgeSoundness` with
the node draw read as a view draw (`PrefixDraw.ofNodesView`). -/
theorem rbrKnowledgeSoundnessOfNodes_iff [Nonempty σ] {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → Generic.Transcript oracleRoles protocol → Type}
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn × inputOracles.Data)
      → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : Generic.Transcript oracleRoles protocol) →
      OracleVerifier.Output StmtOut outputOracles tr.path → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    rbrKnowledgeSoundnessOfNodes V impl relIn relOut draw ε ↔
      rbrKnowledgeSoundness V impl relIn relOut
        (PrefixDraw.ofNodesView draw) (PrefixError.ofNodes oracleRoles ε) := by
  rw [rbrKnowledgeSoundness, PrefixDraw.ofView_ofNodesView]

end OracleVerifier

end Interactive
