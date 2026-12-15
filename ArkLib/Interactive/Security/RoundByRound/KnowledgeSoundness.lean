/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Prefix
public import ArkLib.Interactive.Security.RoundByRound.ToPlain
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
* **The bound.** Each form asks for one such function with the bound of Definition 4.2 at every
  receiver cursor, for every input. As in Definition 4.2, the existential over the later witness
  is inside the event on the challenge.
* **Challenge nodes.** A challenge node (`ChallengeNode`) is a receiver position of the protocol
  tree, identified by its branch path: the branches that the earlier moves select. For
  `plainRoles` and `oracleRoles`, only a public prover message selects a branch, so a challenge
  node is its round together with the earlier public prover messages. A public prover message can
  choose the rest of the protocol, so a round number alone does not name a challenge. Under
  another role assignment a receiver move may also select a branch, and the path then records the
  branch that the challenge selects, which may depend on only part of the challenge.
* **Three forms.** They differ in how the challenge is drawn and what the error reads:
  * `rbrKnowledgeSoundness` is the form to compare with the papers. Each challenge is a fresh
    uniform sample (`challengeQueryImpl`), and the error is one number per challenge node.
  * `rbrKnowledgeSoundnessUsing` takes any challenge draw per challenge node, with one error per
    challenge node. The headline is this form with the uniform draw
    (`rbrKnowledgeSoundness_iff_using`).
  * `rbrKnowledgeSoundnessPrefixDraw` takes a draw `draw : PrefixDraw` that may read the history
    before the challenge, and an error `ε pathPrefix h history` that may read it too. The other
    two forms are the special case where the draw and the error depend only on the challenge
    node.
* **Acceptance.** `Verifier.rbrKnowledgeSoundness` and its two general forms take the
  valid-output event of condition 3 to be `validAcceptance` (`Security/Soundness.lean`) with the
  output relation `relOut`.

`RoundByRound/Extraction.lean` runs the backward maps along a transcript (`extractAlong`) and
names the bad challenges. Its `LocallyBounded` and `LocallyBoundedPrefixDraw` are the bound of
Definition 4.2 for one chosen state function. The lemmas
`OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded` and
`rbrKnowledgeSoundnessPrefixDraw_iff_exists_locallyBoundedPrefixDraw` show that the notion is the
existence of a locally bounded one.

## Statement maps

The witness types, the state and the extraction maps all take the input statement. The state
function may therefore differ from one statement to the next, and
`KnowledgeStateFunction.comapFamily` uses this. It takes a state function `F r` for each parameter
`r` and builds one for statements `x` of another type. At `x`, it is `F (param x)` read at the
statement `f x`. `rbrKnowledgeSoundnessPrefixDraw_comap` transfers round-by-round knowledge
soundness along it. The draw and the error take no statement, and they must be the same for every
`r`. A protocol whose later steps depend on a value of its input is a case of this: the value is
the parameter, read from the statement.

## Oracle verifiers

`OracleVerifier.rbrKnowledgeSoundnessPrefixDraw` is round-by-round knowledge soundness of the
plain verifier `V.toPlain` (`Oracle/ToPlain.lean`). It lets the challenge draw read only the
verifier's view of the history (`PrefixDraw.ofView`), in which each oracle message is a marker.
The state function, its witnesses and maps, and the error still read the full history.
`OracleVerifier.rbrKnowledgeSoundnessUsing` takes a draw and an error per challenge node of the
oracle protocol, and `OracleVerifier.rbrKnowledgeSoundness` fixes the uniform draw.

`OracleProtocolSpec.rbrKnowledgeSoundnessPrefixDraw_toPlain_iff` shows that the conditions on an
oracle protocol and on its plain protocol are the same when the plain draw and error agree with
the oracle ones at matching partial transcripts.
`OracleVerifier.rbrKnowledgeSoundnessPrefixDraw_iff` and
`OracleVerifier.rbrKnowledgeSoundnessUsing_iff` restate the oracle notions over the partial
transcripts of the oracle protocol.

## Differences from the papers

* **Endpoints.** The papers state conditions 1 and 3 as equivalences on one witness type. Here
  `emptyTranscript` and `fullTranscript` are the single directions that extraction uses, and they
  pass through the maps `extractRoot` and `extractLeaf` between separate witness types.
* **The proximity bound.** The definition has no `δ`. A family of relations indexed by `δ` gives
  one instance per `δ`, and each instance chooses its own state function. This gives a family
  `F_δ`, not the single state function and extractor for every `δ` that Definition 4.2 asks
  for. Putting `δ` into the statement instead gives one function, but then its maps may read
  `δ`. `rbrKnowledgeSoundnessPrefixDraw_comap` derives the second encoding from the first, when
  every `δ` has the same draw and error. No theorem here relates either encoding to
  Definition 4.2.
* **The error index.** The papers give one error `ε_i` per round `i`. Here the error is indexed
  by the challenge node, so it may depend on the branches that lead to the challenge. For
  `plainRoles` and `oracleRoles` these are the earlier public prover messages, and the error
  cannot depend on earlier challenges or on the contents of oracle messages. Under a role
  assignment in which a receiver move selects a branch, the error may depend on that earlier
  challenge. For a protocol of fixed shape, one error per round is the special case. The prefix
  form `rbrKnowledgeSoundnessPrefixDraw` lets the error read the whole history.
* **The error takes no statement.** In Definition 4.2 the error `ε_i(x, δ)` may depend on the
  input. Here the error takes no statement, so one bound must hold for every statement. The
  proximity parameter `δ` lives in the relation, as a family (see the proximity bound above).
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
  inside the event on the challenge. [CCHLRRW19] (Definition 5.3) and [ChiesaYogev2024]
  (Definition 31.1.2) define round-by-round soundness, the analogue without witnesses
  (`rbrSoundness`), with fresh uniform challenges and one error per round.

## References

* [Bünz, B., Chiesa, A., Fenzi, G., and Wang, W., *Linear time accumulation
    schemes*][BCFW25]
* [Canetti, R., Chen, Y., Holmgren, J., Lombardi, A., Rothblum, G. N., Rothblum, R. D., and
    Wichs, D., *Fiat-Shamir: from practice to theory*][CCHLRRW19]
* [Chiesa, A. and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
    Agreement*][ABF26]
* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

universe uA vDraw

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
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
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) →
      W stmt tr → Prop) where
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

variable {roles} in
/-- **A knowledge state function along statement maps, from a family.** Let `F r` be a knowledge
state function for each parameter `r`. This is the knowledge state function for statements
`x : StmtIn'` whose witness types, state and maps at `x` are those of `F (param x)` at the
statement `f x`. Its input relation and valid outputs at `x` are those of the parameter `param x`
at `f x`. For one function and no family, `KnowledgeStateFunction.comap`
(`Composition/RoundByRoundKnowledge.lean`) also maps the witnesses. -/
def KnowledgeStateFunction.comapFamily {protocol : FreeM P Unit} {ρ : Type*}
    {StmtIn StmtIn' : Type} {W : ρ → StmtIn → Generic.Transcript roles protocol → Type}
    {WitIn : ρ → StmtIn → Type} {relIn : (r : ρ) → (stmt : StmtIn) → WitIn r stmt → Prop}
    {validOutput : (r : ρ) → (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) →
      W r stmt tr → Prop}
    (F : (r : ρ) →
      KnowledgeStateFunction roles protocol StmtIn (W r) (WitIn r) (relIn r) (validOutput r))
    (param : StmtIn' → ρ) (f : StmtIn' → StmtIn) :
    KnowledgeStateFunction roles protocol StmtIn' (fun x => W (param x) (f x))
      (fun x => WitIn (param x) (f x)) (fun x => relIn (param x) (f x))
      (fun x => validOutput (param x) (f x)) where
  Witness x := (F (param x)).Witness (f x)
  toFun x := (F (param x)).toFun (f x)
  extractRoot x := (F (param x)).extractRoot (f x)
  extractStep x := (F (param x)).extractStep (f x)
  extractLeaf x := (F (param x)).extractLeaf (f x)
  emptyTranscript x := (F (param x)).emptyTranscript (f x)
  proverMove pathPrefix history x := (F (param x)).proverMove pathPrefix history (f x)
  fullTranscript pathPrefix history x := (F (param x)).fullTranscript pathPrefix history (f x)

/-- Round-by-round knowledge soundness with a draw and an error that may read the history, for
any role assignment `roles`. Some knowledge state function `F` satisfies: for every input, every
receiver cursor `pathPrefix` and every history at it, the challenge drawn by `draw` from that
history is bad with probability at most `ε pathPrefix h history`. A challenge is bad if some
witness `wit` makes `F` true after the challenge while `F` is false before it at
`F.extractStep … wit`.

`rbrKnowledgeSoundnessUsing` is the special case of a draw and an error per challenge node, and
`rbrKnowledgeSoundness` fixes the uniform draw. -/
def rbrKnowledgeSoundnessPrefixDraw {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {StmtIn : Type} {WitIn : StmtIn → Type} (protocol : FreeM P Unit)
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (draw : PrefixDraw roles ProbComp protocol) (ε : PrefixError roles protocol) : Prop :=
  ∃ F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput,
    ∀ stmt, ∀ (a : P.A) (next : P.B a → FreeM P Unit)
      (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver)
      (history : PartialTranscriptAt roles pathPrefix),
      Pr{let challenge ← prefixSampleAt roles draw pathPrefix h history}[∃ wit,
        ¬ F.toFun stmt pathPrefix history (F.extractStep stmt pathPrefix history challenge wit) ∧
        F.toFun stmt (pathPrefix.comp (.down (roles.toFunB a challenge) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history challenge) wit] ≤
        ε pathPrefix h history

/-- Round-by-round knowledge soundness with the challenge draw `draw`: the challenge at each
challenge node is drawn by `draw`, and the error `ε` is one number per challenge node. It is
`rbrKnowledgeSoundnessPrefixDraw` with a draw and an error that depend only on the challenge node,
not on the rest of the history. -/
abbrev rbrKnowledgeSoundnessUsing {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {StmtIn : Type} {WitIn : StmtIn → Type} (protocol : FreeM P Unit)
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp) (ε : ChallengeNode roles protocol →
      ℝ≥0∞) : Prop :=
  rbrKnowledgeSoundnessPrefixDraw roles protocol relIn validOutput
    (PrefixDraw.ofNodes roles draw) (PrefixError.ofNodes roles ε)

/-- **Round-by-round knowledge soundness** with fresh uniform challenges and one error per
challenge node. Some knowledge state function `F` satisfies: for every input, every receiver
cursor and every history at it, a fresh uniform challenge (`challengeQueryImpl`) is bad with
probability at most the error `ε c` of its challenge node `c`. A challenge node is a receiver
position of the protocol tree, identified by the branches that lead to it (`ChallengeNode`). A
challenge is bad if some witness `wit` makes `F` true after the challenge while `F` is false
before it at `F.extractStep … wit`.

This is a variant of round-by-round knowledge soundness as BCFW25 Definition 4.2 states it: the
challenge draw and the bad event are those of that definition, and "Differences from the papers"
in the module docstring lists every difference. [ABF26] has the same existential over the later
witness. [CCHLRRW19] and [ChiesaYogev2024] state round-by-round soundness without a witness, and
the knowledge formulation of [ChiesaYogev2024] has a different bad event. In particular, the
error takes no statement, so one bound holds for every input. For `plainRoles` and `oracleRoles`
a challenge node is its round together with the earlier public prover messages, so the error
cannot depend on earlier challenges or on the contents of oracle messages. Under a role
assignment in which a receiver move selects a branch, the error may depend on the branch that an
earlier challenge selects.

`rbrKnowledgeSoundnessUsing` takes any draw per challenge node
(`rbrKnowledgeSoundness_iff_using`), and `rbrKnowledgeSoundnessPrefixDraw` lets the draw and the
error read the whole history. -/
abbrev rbrKnowledgeSoundness {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {StmtIn : Type} {WitIn : StmtIn → Type} (protocol : FreeM P Unit)
    [∀ c, SampleableType (challengeSpec roles protocol c)]
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (ε : ChallengeNode roles protocol → ℝ≥0∞) : Prop :=
  rbrKnowledgeSoundnessUsing roles protocol relIn validOutput (challengeQueryImpl roles protocol) ε

/-- Round-by-round knowledge soundness is `rbrKnowledgeSoundnessUsing` with the uniform draw
`challengeQueryImpl`. -/
theorem rbrKnowledgeSoundness_iff_using {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {StmtIn : Type} {WitIn : StmtIn → Type} (protocol : FreeM P Unit)
    [∀ c, SampleableType (challengeSpec roles protocol c)]
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (ε : ChallengeNode roles protocol → ℝ≥0∞) :
    rbrKnowledgeSoundness roles protocol relIn validOutput ε ↔
      rbrKnowledgeSoundnessUsing roles protocol relIn validOutput
        (challengeQueryImpl roles protocol) ε :=
  Iff.rfl

/-- **Round-by-round knowledge soundness along statement maps, from a family.** For every
parameter `r`, let the protocol be round-by-round knowledge sound from `relIn r` to
`validOutput r`, with one draw and one error for all `r`. Then it is round-by-round knowledge sound
for statements `x : StmtIn'`, from `relIn (param x) (f x)` to `validOutput (param x) (f x)`, with
the same draw and error. At `x`, the knowledge state function is the one for the parameter
`param x`, read at the statement `f x` (`KnowledgeStateFunction.comapFamily`).

Two cases are common. For a constant family, this is precomposition with the statement map `f`.
For `f := id`, the parameter `param x` is part of the statement: the later steps of a protocol may
depend on a value of its input. -/
theorem rbrKnowledgeSoundnessPrefixDraw_comap {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly}
    {protocol : FreeM P Unit} {ρ : Type*} {StmtIn StmtIn' : Type} {WitIn : ρ → StmtIn → Type}
    {W : ρ → StmtIn → Generic.Transcript roles protocol → Type}
    {relIn : (r : ρ) → (stmt : StmtIn) → WitIn r stmt → Prop}
    {validOutput : (r : ρ) → (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) →
      W r stmt tr → Prop}
    {draw : PrefixDraw roles ProbComp protocol} {ε : PrefixError roles protocol}
    (param : StmtIn' → ρ) (f : StmtIn' → StmtIn)
    (h : ∀ r, rbrKnowledgeSoundnessPrefixDraw roles protocol (relIn r) (validOutput r) draw ε) :
    rbrKnowledgeSoundnessPrefixDraw roles protocol (WitIn := fun x => WitIn (param x) (f x))
      (W := fun x => W (param x) (f x)) (fun x => relIn (param x) (f x))
      (fun x => validOutput (param x) (f x)) draw ε := by
  choose F hF using h
  exact ⟨.comapFamily F param f, fun x => hF (param x) (f x)⟩

/-- Round-by-round knowledge soundness of a plain verifier, with a draw and an error that may read
the history: `Interactive.rbrKnowledgeSoundnessPrefixDraw` for `plainRoles`.

A valid output at a complete transcript `tr` is an output witness `wit : W stmt tr` such that
the verifier may accept `tr` (`V.validAcceptance`) with an output statement `t` satisfying
`relOut stmt tr t wit`. The state type `σ` is nonempty, as for `Verifier.rbrSoundness`. -/
abbrev Verifier.rbrKnowledgeSoundnessPrefixDraw {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {WitIn : StmtIn → Type}
    {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
    {W : StmtIn → Transcript protocol → Type} (V : Verifier ambient protocol StmtIn
      StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W
    stmt tr → Prop)
    (draw : PrefixDraw plainRoles ProbComp protocol)
    (ε : PrefixError plainRoles protocol) : Prop :=
  Interactive.rbrKnowledgeSoundnessPrefixDraw plainRoles protocol relIn
    (fun stmt transcript wit => V.validAcceptance impl stmt transcript
      {stmtOut | relOut stmt transcript stmtOut wit}) draw ε

/-- Round-by-round knowledge soundness of a plain verifier with the challenge draw `draw`:
`Verifier.rbrKnowledgeSoundnessPrefixDraw` with a draw and an error that depend only on the
challenge node. -/
abbrev Verifier.rbrKnowledgeSoundnessUsing {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {WitIn : StmtIn → Type}
    {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
    {W : StmtIn → Transcript protocol → Type} (V : Verifier ambient protocol StmtIn
      StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W
    stmt tr → Prop)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) : Prop :=
  Verifier.rbrKnowledgeSoundnessPrefixDraw V impl relIn relOut
    (PrefixDraw.ofNodes plainRoles draw) (PrefixError.ofNodes plainRoles ε)

/-- **Round-by-round knowledge soundness of a plain verifier**, with fresh uniform challenges
(`challengeQueryImpl`) and one error per challenge node: `Interactive.rbrKnowledgeSoundness` for
`plainRoles`, with the valid output of `Verifier.rbrKnowledgeSoundnessPrefixDraw`. -/
abbrev Verifier.rbrKnowledgeSoundness {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {WitIn : StmtIn → Type}
    {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {W : StmtIn → Transcript protocol → Type} (V : Verifier ambient protocol StmtIn
      StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W
    stmt tr → Prop)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) : Prop :=
  Verifier.rbrKnowledgeSoundnessUsing V impl relIn relOut (challengeQueryImpl plainRoles protocol) ε

/-- Round-by-round knowledge soundness of a plain verifier is
`Verifier.rbrKnowledgeSoundnessUsing` with the uniform draw `challengeQueryImpl`. -/
theorem Verifier.rbrKnowledgeSoundness_iff_using {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {WitIn : StmtIn → Type}
    {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {W : StmtIn → Transcript protocol → Type} (V : Verifier ambient protocol StmtIn
      StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn) → (tr : Transcript protocol) → StmtOut → W
    stmt tr → Prop)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) :
    V.rbrKnowledgeSoundness impl relIn relOut ε ↔
      V.rbrKnowledgeSoundnessUsing impl relIn relOut (challengeQueryImpl plainRoles protocol) ε :=
  Iff.rfl

namespace OracleProtocolSpec

/-- A value of a family moved along an equation of indices satisfies a predicate exactly when the
original value does. -/
private theorem cast_congrArg_iff {α : Sort _} {G : α → Type} (T : (s : α) → G s → Prop)
    {s s' : α} (e : s = s') (w : G s) : T s' (cast (congrArg G e) w) ↔ T s w := by
  subst e
  rfl

/-- The step map of a family over plain prefixes, read at the plain prefixes of oracle prefixes:
from a value after the oracle move `x` to a value before it. -/
private def stepToPlain {protocol : OracleProtocolSpec}
    (G : (t : ProtocolSpec) → (Σ pathPrefix : Cursor.Spine protocol.toPlain t,
      PartialTranscriptAt plainRoles pathPrefix) → Type)
    (step : ∀ {a next} (pathPrefix : Cursor.Spine protocol.toPlain (.liftBind a next))
      (history : PartialTranscriptAt plainRoles pathPrefix) (x : Move plainRoles a),
      G _ ⟨pathPrefix.comp (.down (plainRoles.toFunB a x) (.root _)),
        PartialTranscriptAt.snoc plainRoles pathPrefix history x⟩ → G _ ⟨pathPrefix, history⟩) :
    {a : OraclePos} → {next : OraclePoly.B a → OracleProtocolSpec} →
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) →
    (history : PartialTranscriptAt oracleRoles pathPrefix) → (x : Move oracleRoles a) →
    G _ (prefixToPlain (pathPrefix.comp (.down (oracleRoles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc oracleRoles pathPrefix history x)) →
    G _ (prefixToPlain pathPrefix history)
  | .message _, _, pathPrefix, history, x, wit =>
    step (prefixToPlain pathPrefix history).1 (prefixToPlain pathPrefix history).2 x
      (cast (congrArg (G _) (prefixToPlain_snoc_message pathPrefix history x)) wit)
  | .challenge _, _, pathPrefix, history, x, wit =>
    step (prefixToPlain pathPrefix history).1 (prefixToPlain pathPrefix history).2 x
      (cast (congrArg (G _) (prefixToPlain_snoc_challenge pathPrefix history x)) wit)
  | .oracle _ _, _, pathPrefix, history, x, wit =>
    step (a := .message _) (prefixToPlain pathPrefix history).1
      (prefixToPlain pathPrefix history).2 x
      (cast (congrArg (G _) (prefixToPlain_snoc_oracle pathPrefix history x)) wit)

/-- The step map of a family over oracle prefixes, read at plain prefixes: at the plain prefix of
the oracle prefix `o` (the equation `e`), from a value after the plain move `x` to a value at
`o`. -/
private def stepOfPlain {protocol : OracleProtocolSpec}
    (G : (Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine protocol t,
      PartialTranscriptAt oracleRoles pathPrefix) → Type)
    (step : ∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (history : PartialTranscriptAt oracleRoles pathPrefix) (x : Move oracleRoles a),
      G ⟨_, pathPrefix.comp (.down (oracleRoles.toFunB a x) (.root _)),
        PartialTranscriptAt.snoc oracleRoles pathPrefix history x⟩ → G ⟨_, pathPrefix, history⟩) :
    (o : Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine protocol t,
      PartialTranscriptAt oracleRoles pathPrefix) →
    {a : PlainPos} → {next : PlainPoly.B a → ProtocolSpec} →
    {pathPrefix : Cursor.Spine protocol.toPlain (.liftBind a next)} →
    {history : PartialTranscriptAt plainRoles pathPrefix} →
    (⟨o.1.toPlain, (prefixToPlain o.2.1 o.2.2).1, (prefixToPlain o.2.1 o.2.2).2⟩ :
      Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine protocol.toPlain t,
        PartialTranscriptAt plainRoles pathPrefix) = ⟨_, pathPrefix, history⟩ →
    (x : Move plainRoles a) →
    G (prefixOfPlain protocol (pathPrefix.comp (.down (plainRoles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc plainRoles pathPrefix history x)) → G o
  | ⟨.pure _, _, _⟩, _, _, _, _, e, _, _ => nomatch e
  | ⟨.liftBind (.message _) _, pathPrefix, history⟩, _, _, _, _, rfl, x, wit =>
    step pathPrefix history x
      (cast (congrArg G (prefixOfPlain_snoc_message pathPrefix history x)) wit)
  | ⟨.liftBind (.challenge _) _, pathPrefix, history⟩, _, _, _, _, rfl, x, wit =>
    step pathPrefix history x
      (cast (congrArg G (prefixOfPlain_snoc_challenge pathPrefix history x)) wit)
  | ⟨.liftBind (.oracle _ _) _, pathPrefix, history⟩, _, _, _, _, rfl, x, wit =>
    step pathPrefix history x
      (cast (congrArg G (prefixOfPlain_snoc_oracle pathPrefix history x)) wit)

/-- The leaf map of a family over oracle prefixes, read at plain prefixes: at the plain prefix of
the oracle prefix `o` (the equation `e`), from an output witness to a value at `o`. -/
private def leafOfPlain {protocol : OracleProtocolSpec} {W : OracleTranscript protocol → Type}
    (G : (Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine protocol t,
      PartialTranscriptAt oracleRoles pathPrefix) → Type)
    (leaf : ∀ (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩))
      (history : PartialTranscriptAt oracleRoles pathPrefix),
      W (PartialTranscriptAt.complete oracleRoles pathPrefix history) →
        G ⟨_, pathPrefix, history⟩) :
    (o : Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine protocol t,
      PartialTranscriptAt oracleRoles pathPrefix) →
    {pathPrefix : Cursor.Spine protocol.toPlain (.pure ⟨⟩)} →
    {history : PartialTranscriptAt plainRoles pathPrefix} →
    (⟨o.1.toPlain, (prefixToPlain o.2.1 o.2.2).1, (prefixToPlain o.2.1 o.2.2).2⟩ :
      Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine protocol.toPlain t,
        PartialTranscriptAt plainRoles pathPrefix) = ⟨_, pathPrefix, history⟩ →
    W (protocol.ofPlainTranscript (PartialTranscriptAt.complete plainRoles pathPrefix history)) →
      G o
  | ⟨.pure ⟨⟩, pathPrefix, history⟩, _, _, rfl, wit =>
    leaf pathPrefix history
      (cast (congrArg W (ofPlainTranscript_complete_prefixToPlain pathPrefix history)) wit)
  | ⟨.liftBind (.message _) _, _, _⟩, _, _, e, _ => nomatch e
  | ⟨.liftBind (.challenge _) _, _, _⟩, _, _, e, _ => nomatch e
  | ⟨.liftBind (.oracle _ _) _, _, _⟩, _, _, e, _ => nomatch e

/-- At the oracle prefix `o = ⟨_, pathPrefix, history⟩`, `stepOfPlain` after a prover message is the
oracle step map. -/
private theorem stepOfPlain_message {protocol : OracleProtocolSpec}
    (G : (Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine protocol t,
      PartialTranscriptAt oracleRoles pathPrefix) → Type)
    (step : ∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (history : PartialTranscriptAt oracleRoles pathPrefix) (x : Move oracleRoles a),
      G ⟨_, pathPrefix.comp (.down (oracleRoles.toFunB a x) (.root _)),
        PartialTranscriptAt.snoc oracleRoles pathPrefix history x⟩ → G ⟨_, pathPrefix, history⟩)
    (T : (o : Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine protocol t,
      PartialTranscriptAt oracleRoles pathPrefix) → G o → Prop)
    {X : Type} {next : X → OracleProtocolSpec}
    {pathPrefix : Cursor.Spine protocol (.liftBind (.message X) next)}
    {history : PartialTranscriptAt oracleRoles pathPrefix} {o} (ho : o = ⟨_, pathPrefix, history⟩)
    (e : (⟨o.1.toPlain, (prefixToPlain o.2.1 o.2.2).1, (prefixToPlain o.2.1 o.2.2).2⟩ :
      Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine protocol.toPlain t,
        PartialTranscriptAt plainRoles pathPrefix) =
      ⟨_, (prefixToPlain pathPrefix history).1, (prefixToPlain pathPrefix history).2⟩)
    (x : X) (wit) :
    T o (stepOfPlain G step o (a := .message X) e x wit) ↔
      T ⟨_, pathPrefix, history⟩ (step pathPrefix history x
        (cast (congrArg G (prefixOfPlain_snoc_message pathPrefix history x)) wit)) := by
  subst ho
  rfl

/-- At the oracle prefix `o = ⟨_, pathPrefix, history⟩`, `stepOfPlain` after an oracle message is
the oracle step map. -/
private theorem stepOfPlain_oracle {protocol : OracleProtocolSpec}
    (G : (Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine protocol t,
      PartialTranscriptAt oracleRoles pathPrefix) → Type)
    (step : ∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (history : PartialTranscriptAt oracleRoles pathPrefix) (x : Move oracleRoles a),
      G ⟨_, pathPrefix.comp (.down (oracleRoles.toFunB a x) (.root _)),
        PartialTranscriptAt.snoc oracleRoles pathPrefix history x⟩ → G ⟨_, pathPrefix, history⟩)
    (T : (o : Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine protocol t,
      PartialTranscriptAt oracleRoles pathPrefix) → G o → Prop)
    {X : Type} {I : OracleInterface X} {next : Unit → OracleProtocolSpec}
    {pathPrefix : Cursor.Spine protocol (.liftBind (.oracle X I) next)}
    {history : PartialTranscriptAt oracleRoles pathPrefix} {o} (ho : o = ⟨_, pathPrefix, history⟩)
    (e : (⟨o.1.toPlain, (prefixToPlain o.2.1 o.2.2).1, (prefixToPlain o.2.1 o.2.2).2⟩ :
      Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine protocol.toPlain t,
        PartialTranscriptAt plainRoles pathPrefix) =
      ⟨_, (prefixToPlain pathPrefix history).1, (prefixToPlain pathPrefix history).2⟩)
    (x : X) (wit) :
    T o (stepOfPlain G step o (a := .message X) e x wit) ↔
      T ⟨_, pathPrefix, history⟩ (step pathPrefix history x
        (cast (congrArg G (prefixOfPlain_snoc_oracle pathPrefix history x)) wit)) := by
  subst ho
  rfl

/-- At the oracle prefix `o = ⟨_, pathPrefix, history⟩`, `stepOfPlain` after a challenge is the
oracle step map. -/
private theorem stepOfPlain_challenge {protocol : OracleProtocolSpec}
    (G : (Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine protocol t,
      PartialTranscriptAt oracleRoles pathPrefix) → Type)
    (step : ∀ {a next} (pathPrefix : Cursor.Spine protocol (.liftBind a next))
      (history : PartialTranscriptAt oracleRoles pathPrefix) (x : Move oracleRoles a),
      G ⟨_, pathPrefix.comp (.down (oracleRoles.toFunB a x) (.root _)),
        PartialTranscriptAt.snoc oracleRoles pathPrefix history x⟩ → G ⟨_, pathPrefix, history⟩)
    (T : (o : Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine protocol t,
      PartialTranscriptAt oracleRoles pathPrefix) → G o → Prop)
    {C : Type} {next : Unit → OracleProtocolSpec}
    {pathPrefix : Cursor.Spine protocol (.liftBind (.challenge C) next)}
    {history : PartialTranscriptAt oracleRoles pathPrefix} {o} (ho : o = ⟨_, pathPrefix, history⟩)
    (e : (⟨o.1.toPlain, (prefixToPlain o.2.1 o.2.2).1, (prefixToPlain o.2.1 o.2.2).2⟩ :
      Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine protocol.toPlain t,
        PartialTranscriptAt plainRoles pathPrefix) =
      ⟨_, (prefixToPlain pathPrefix history).1, (prefixToPlain pathPrefix history).2⟩)
    (c : C) (wit) :
    T o (stepOfPlain G step o (a := .challenge C) e c wit) ↔
      T ⟨_, pathPrefix, history⟩ (step pathPrefix history c
        (cast (congrArg G (prefixOfPlain_snoc_challenge pathPrefix history c)) wit)) := by
  subst ho
  rfl

/-- At the oracle prefix `o = ⟨_, pathPrefix, history⟩`, `leafOfPlain` is the oracle leaf map. -/
private theorem leafOfPlain_spec {protocol : OracleProtocolSpec}
    {W : OracleTranscript protocol → Type}
    (G : (Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine protocol t,
      PartialTranscriptAt oracleRoles pathPrefix) → Type)
    (leaf : ∀ (pathPrefix : Cursor.Spine protocol (.pure ⟨⟩))
      (history : PartialTranscriptAt oracleRoles pathPrefix),
      W (PartialTranscriptAt.complete oracleRoles pathPrefix history) →
        G ⟨_, pathPrefix, history⟩)
    (T : (o : Σ t : OracleProtocolSpec, Σ pathPrefix : Cursor.Spine protocol t,
      PartialTranscriptAt oracleRoles pathPrefix) → G o → Prop)
    {pathPrefix : Cursor.Spine protocol (.pure ⟨⟩)}
    {history : PartialTranscriptAt oracleRoles pathPrefix} {o} (ho : o = ⟨_, pathPrefix, history⟩)
    (e : (⟨o.1.toPlain, (prefixToPlain o.2.1 o.2.2).1, (prefixToPlain o.2.1 o.2.2).2⟩ :
      Σ t : ProtocolSpec, Σ pathPrefix : Cursor.Spine protocol.toPlain t,
        PartialTranscriptAt plainRoles pathPrefix) =
      ⟨_, (prefixToPlain pathPrefix history).1, (prefixToPlain pathPrefix history).2⟩)
    (wit) :
    T o (leafOfPlain G leaf o e wit) ↔
      T ⟨_, pathPrefix, history⟩ (leaf pathPrefix history
        (cast (congrArg W (ofPlainTranscript_complete_prefixToPlain pathPrefix history)) wit)) := by
  subst ho
  rfl

/-- Round-by-round knowledge soundness of an oracle protocol is round-by-round knowledge soundness
of its plain protocol, with the same output witnesses and valid outputs read through
`ofPlainTranscript`. The plain draw and the plain error must agree with the oracle ones at the
plain prefix of every oracle challenge prefix (`hDraw`, `hError`); `prefixDrawToPlain` gives such
a draw and error. The witness types of the two state functions differ, so the proof moves
witnesses along the match of partial transcripts in `RoundByRound/ToPlain.lean`. -/
theorem rbrKnowledgeSoundnessPrefixDraw_toPlain_iff {StmtIn : Type} {WitIn : StmtIn → Type}
    (protocol : OracleProtocolSpec) {W : StmtIn → OracleTranscript protocol → Type}
    (relIn : (stmt : StmtIn) → WitIn stmt → Prop)
    (validOutput : (stmt : StmtIn) → (tr : OracleTranscript protocol) → W stmt tr → Prop)
    (draw : PrefixDraw oracleRoles ProbComp protocol) (ε : PrefixError oracleRoles protocol)
    (plainDraw : PrefixDraw plainRoles ProbComp protocol.toPlain)
    (plainError : PrefixError plainRoles protocol.toPlain)
    (hDraw : ∀ {C : Type} {next : Unit → OracleProtocolSpec}
      (pathPrefix : Cursor.Spine protocol (.liftBind (.challenge C) next))
      (history : PartialTranscriptAt oracleRoles pathPrefix),
      plainDraw (prefixToPlain pathPrefix history).1 rfl (prefixToPlain pathPrefix history).2 =
        draw pathPrefix rfl history)
    (hError : ∀ {C : Type} {next : Unit → OracleProtocolSpec}
      (pathPrefix : Cursor.Spine protocol (.liftBind (.challenge C) next))
      (history : PartialTranscriptAt oracleRoles pathPrefix),
      plainError (prefixToPlain pathPrefix history).1 rfl (prefixToPlain pathPrefix history).2 =
        ε pathPrefix rfl history) :
    rbrKnowledgeSoundnessPrefixDraw plainRoles protocol.toPlain
        (W := fun stmt transcript => W stmt (protocol.ofPlainTranscript transcript)) relIn
        (fun stmt transcript wit => validOutput stmt (protocol.ofPlainTranscript transcript) wit)
        plainDraw plainError ↔
      rbrKnowledgeSoundnessPrefixDraw oracleRoles protocol relIn validOutput draw ε := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨{
      Witness := fun stmt _ pathPrefix history =>
        F.Witness stmt (prefixToPlain pathPrefix history).1 (prefixToPlain pathPrefix history).2
      toFun := fun stmt _ pathPrefix history wit =>
        F.toFun stmt (prefixToPlain pathPrefix history).1 (prefixToPlain pathPrefix history).2 wit
      extractRoot := F.extractRoot
      extractStep := fun stmt _ _ pathPrefix history x wit =>
        stepToPlain (fun _ rest => F.Witness stmt rest.1 rest.2) (F.extractStep stmt)
          pathPrefix history x wit
      extractLeaf := fun stmt pathPrefix history wit =>
        F.extractLeaf stmt (prefixToPlain pathPrefix history).1 (prefixToPlain pathPrefix history).2
          (cast (congrArg (W stmt)
            (ofPlainTranscript_complete_prefixToPlain pathPrefix history).symm) wit)
      emptyTranscript := F.emptyTranscript
      proverMove := ?_
      fullTranscript := ?_ }, ?_⟩
    · intro a next pathPrefix history stmt hsender x wit htrue
      cases a with
      | message X =>
        exact F.proverMove (a := .message X) _ _ stmt rfl x _
          ((cast_congrArg_iff (G := fun rest => F.Witness stmt rest.1 rest.2)
            (fun rest w => F.toFun stmt rest.1 rest.2 w)
            (prefixToPlain_snoc_message pathPrefix history x) wit).2 htrue)
      | oracle X I =>
        exact F.proverMove (a := .message X) _ _ stmt rfl x _
          ((cast_congrArg_iff (G := fun rest => F.Witness stmt rest.1 rest.2)
            (fun rest w => F.toFun stmt rest.1 rest.2 w)
            (prefixToPlain_snoc_oracle pathPrefix history x) wit).2 htrue)
      | challenge C => cases hsender
    · intro pathPrefix history stmt wit hvalid
      exact F.fullTranscript _ _ stmt _
        ((cast_congrArg_iff (G := W stmt) (fun transcript w => validOutput stmt transcript w)
          (ofPlainTranscript_complete_prefixToPlain pathPrefix history).symm wit).2 hvalid)
    · intro stmt a next pathPrefix hreceiver history
      cases a with
      | challenge C =>
        dsimp only [prefixSampleAt]
        rw [← hDraw pathPrefix history, ← hError pathPrefix history]
        refine le_trans (prEvent_mono _ _ _ ?_)
          (hF stmt _ _ (prefixToPlain pathPrefix history).1 rfl
            (prefixToPlain pathPrefix history).2)
        rintro c ⟨wit, hnot, htrue⟩
        exact ⟨cast (congrArg (fun rest => F.Witness stmt rest.1 rest.2)
            (prefixToPlain_snoc_challenge pathPrefix history c)) wit, hnot,
          (cast_congrArg_iff (G := fun rest => F.Witness stmt rest.1 rest.2)
            (fun rest w => F.toFun stmt rest.1 rest.2 w)
            (prefixToPlain_snoc_challenge pathPrefix history c) wit).2 htrue⟩
      | message X => cases hreceiver
      | oracle X I => cases hreceiver
  · rintro ⟨F, hF⟩
    refine ⟨{
      Witness := fun stmt _ pathPrefix history =>
        F.Witness stmt (prefixOfPlain protocol pathPrefix history).2.1
          (prefixOfPlain protocol pathPrefix history).2.2
      toFun := fun stmt _ pathPrefix history wit =>
        F.toFun stmt (prefixOfPlain protocol pathPrefix history).2.1
          (prefixOfPlain protocol pathPrefix history).2.2 wit
      extractRoot := fun stmt wit => F.extractRoot stmt
        (cast (congrArg (fun o => F.Witness stmt o.2.1 o.2.2)
          (prefixOfPlain_prefixToPlain (.root protocol) ⟨⟩)) wit)
      extractStep := fun stmt _ _ pathPrefix history x wit =>
        stepOfPlain (fun o => F.Witness stmt o.2.1 o.2.2) (F.extractStep stmt)
          (prefixOfPlain protocol pathPrefix history)
          (prefixToPlain_prefixOfPlain protocol pathPrefix history) x wit
      extractLeaf := fun stmt pathPrefix history wit =>
        leafOfPlain (W := W stmt) (fun o => F.Witness stmt o.2.1 o.2.2) (F.extractLeaf stmt)
          (prefixOfPlain protocol pathPrefix history)
          (prefixToPlain_prefixOfPlain protocol pathPrefix history) wit
      emptyTranscript := fun stmt wit htrue => F.emptyTranscript stmt _
        ((cast_congrArg_iff (G := fun o => F.Witness stmt o.2.1 o.2.2)
          (fun o w => F.toFun stmt o.2.1 o.2.2 w)
          (prefixOfPlain_prefixToPlain (.root protocol) ⟨⟩) wit).2 htrue)
      proverMove := ?_
      fullTranscript := ?_ }, ?_⟩
    · intro a' next' pathPrefix' history' stmt hsender x wit htrue
      obtain ⟨t, pathPrefix, history, e⟩ := exists_prefixToPlain protocol pathPrefix' history'
      rcases t with _ | ⟨a, next⟩
      · cases e
      cases a with
      | message X =>
        cases e
        refine (stepOfPlain_message (fun o => F.Witness stmt o.2.1 o.2.2) (F.extractStep stmt)
          (fun o w => F.toFun stmt o.2.1 o.2.2 w)
          (prefixOfPlain_prefixToPlain pathPrefix history) _ x wit).2 ?_
        exact F.proverMove pathPrefix history stmt rfl x _
          ((cast_congrArg_iff (G := fun o => F.Witness stmt o.2.1 o.2.2)
            (fun o w => F.toFun stmt o.2.1 o.2.2 w)
            (prefixOfPlain_snoc_message pathPrefix history x) wit).2 htrue)
      | oracle X I =>
        cases e
        refine (stepOfPlain_oracle (fun o => F.Witness stmt o.2.1 o.2.2) (F.extractStep stmt)
          (fun o w => F.toFun stmt o.2.1 o.2.2 w)
          (prefixOfPlain_prefixToPlain pathPrefix history) _ x wit).2 ?_
        exact F.proverMove pathPrefix history stmt rfl x _
          ((cast_congrArg_iff (G := fun o => F.Witness stmt o.2.1 o.2.2)
            (fun o w => F.toFun stmt o.2.1 o.2.2 w)
            (prefixOfPlain_snoc_oracle pathPrefix history x) wit).2 htrue)
      | challenge C =>
        cases e
        cases hsender
    · intro pathPrefix' history' stmt wit hvalid
      obtain ⟨t, pathPrefix, history, e⟩ := exists_prefixToPlain protocol pathPrefix' history'
      rcases t with ⟨⟨⟩⟩ | ⟨a, next⟩
      · cases e
        refine (leafOfPlain_spec (W := W stmt) (fun o => F.Witness stmt o.2.1 o.2.2)
          (F.extractLeaf stmt) (fun o w => F.toFun stmt o.2.1 o.2.2 w)
          (prefixOfPlain_prefixToPlain pathPrefix history) _ wit).2 ?_
        exact F.fullTranscript pathPrefix history stmt _
          ((cast_congrArg_iff (G := W stmt) (fun transcript w => validOutput stmt transcript w)
            (ofPlainTranscript_complete_prefixToPlain pathPrefix history) wit).2 hvalid)
      · cases a <;> cases e
    · intro stmt a' next' pathPrefix' hreceiver history'
      obtain ⟨t, pathPrefix, history, e⟩ := exists_prefixToPlain protocol pathPrefix' history'
      rcases t with _ | ⟨a, next⟩
      · cases e
      cases a with
      | challenge C =>
        cases e
        dsimp only [prefixSampleAt]
        rw [hDraw pathPrefix history, hError pathPrefix history]
        refine le_trans (prEvent_mono _ _ _ ?_) (hF stmt _ _ pathPrefix rfl history)
        rintro c ⟨wit, hnot, htrue⟩
        exact ⟨cast (congrArg (fun o => F.Witness stmt o.2.1 o.2.2)
            (prefixOfPlain_snoc_challenge pathPrefix history c)) wit,
          fun hfalse => hnot ((stepOfPlain_challenge (fun o => F.Witness stmt o.2.1 o.2.2)
            (F.extractStep stmt) (fun o w => F.toFun stmt o.2.1 o.2.2 w)
            (prefixOfPlain_prefixToPlain pathPrefix history) _ c wit).2 hfalse),
          (cast_congrArg_iff (G := fun o => F.Witness stmt o.2.1 o.2.2)
            (fun o w => F.toFun stmt o.2.1 o.2.2 w)
            (prefixOfPlain_snoc_challenge pathPrefix history c) wit).2 htrue⟩
      | message X =>
        cases e
        cases hreceiver
      | oracle X I =>
        cases e
        cases hreceiver

end OracleProtocolSpec

namespace OracleVerifier
variable {StmtIn : Type} {protocol : OracleProtocolSpec}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}

/-- The plain valid acceptance of `V.toPlain`, at the empty state of the empty spec, is oracle valid
acceptance on the oracle transcript. -/
private theorem toPlain_validAcceptance_ofPlainTranscript
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn × inputOracles.Data) (transcript : Transcript protocol.toPlain)
    (outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)) :
    V.toPlain.validAcceptance (σ := Unit) QueryImpl.empty stmt transcript outputLanguage ↔
      V.validAcceptance stmt (protocol.ofPlainTranscript transcript) outputLanguage := by
  rw [← toPlain_validAcceptance_iff (σ := Unit) V QueryImpl.empty,
    OracleProtocolSpec.toPlainTranscript_ofPlainTranscript]

/-- Round-by-round knowledge soundness of an oracle verifier, with a draw and an error that may
read the history: round-by-round knowledge soundness of its plain verifier `V.toPlain`, whose
decision queries the empty spec. The input is a pair `(x, d)` with the input oracle data. Output
witnesses and the output relation read the oracle transcript (`ofPlainTranscript`). The challenge
draw reads only the verifier's view of the history (`PrefixDraw.ofView`), where each oracle message
is a marker. The state function, its maps and the error read the full history.

`rbrKnowledgeSoundnessPrefixDraw_iff` states it over the partial transcripts of the oracle
protocol. -/
abbrev rbrKnowledgeSoundnessPrefixDraw {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol)
    (ε : PrefixError oracleRoles protocol) : Prop :=
  V.toPlain.rbrKnowledgeSoundnessPrefixDraw (σ := Unit) QueryImpl.empty relIn
    (W := fun stmt transcript => W stmt (protocol.ofPlainTranscript transcript))
    (fun stmt transcript stmtOut wit =>
      relOut stmt (protocol.ofPlainTranscript transcript) stmtOut wit)
    (protocol.prefixDrawToPlain (PrefixDraw.ofView draw))
    (protocol.prefixDrawToPlain (m := fun _ => ℝ≥0∞) ε)

/-- `OracleVerifier.rbrKnowledgeSoundnessPrefixDraw` over the partial transcripts of the oracle
protocol: some knowledge state function on oracle prefixes bounds every challenge, with the valid
output `V.validAcceptance`. -/
theorem rbrKnowledgeSoundnessPrefixDraw_iff {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : PrefixDraw viewRoles ProbComp protocol)
    (ε : PrefixError oracleRoles protocol) :
    V.rbrKnowledgeSoundnessPrefixDraw relIn relOut draw ε ↔
      Interactive.rbrKnowledgeSoundnessPrefixDraw oracleRoles protocol relIn
        (fun stmt transcript wit => V.validAcceptance stmt transcript
          {stmtOut | relOut stmt transcript stmtOut wit})
        (PrefixDraw.ofView draw) ε := by
  refine Iff.trans ?_
    (OracleProtocolSpec.rbrKnowledgeSoundnessPrefixDraw_toPlain_iff protocol _ _ _ _ _ _
    (fun pathPrefix history => OracleProtocolSpec.prefixDrawToPlain_prefixToPlain _ pathPrefix
      history
      rfl rfl)
    (fun pathPrefix history => OracleProtocolSpec.prefixDrawToPlain_prefixToPlain _ pathPrefix
      history
      rfl rfl))
  simp only [rbrKnowledgeSoundnessPrefixDraw, Verifier.rbrKnowledgeSoundnessPrefixDraw,
    toPlain_validAcceptance_ofPlainTranscript]

/-- Round-by-round knowledge soundness of an oracle verifier with the challenge draw `draw`, which
draws the challenge at each challenge node of the oracle protocol, and one error per challenge
node. It is round-by-round knowledge soundness of `V.toPlain` with the draw `plainDrawImpl` and the
error of the erased node. A node draw reads nothing of the history, so it is also a view draw
(`rbrKnowledgeSoundnessUsing_iff_prefixDraw`). -/
abbrev rbrKnowledgeSoundnessUsing {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) : Prop :=
  V.toPlain.rbrKnowledgeSoundnessUsing (σ := Unit) QueryImpl.empty relIn
    (W := fun stmt transcript => W stmt (protocol.ofPlainTranscript transcript))
    (fun stmt transcript stmtOut wit =>
      relOut stmt (protocol.ofPlainTranscript transcript) stmtOut wit)
    (protocol.plainDrawImpl draw) (fun c => ε c.erase)

/-- **Round-by-round knowledge soundness of an oracle verifier**, with fresh uniform challenges
(`challengeQueryImpl`) and one error per challenge node of the oracle protocol. It is
`OracleVerifier.rbrKnowledgeSoundnessUsing` with the uniform draw
(`rbrKnowledgeSoundness_iff_using`). `Interactive.rbrKnowledgeSoundness` compares the notion with
the literature. -/
abbrev rbrKnowledgeSoundness [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) : Prop :=
  V.rbrKnowledgeSoundnessUsing relIn relOut (challengeQueryImpl oracleRoles protocol) ε

/-- Round-by-round knowledge soundness of an oracle verifier is
`OracleVerifier.rbrKnowledgeSoundnessUsing` with the uniform draw `challengeQueryImpl`. -/
theorem rbrKnowledgeSoundness_iff_using
    [∀ c, SampleableType (challengeSpec oracleRoles protocol c)]
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    V.rbrKnowledgeSoundness relIn relOut ε ↔
      V.rbrKnowledgeSoundnessUsing relIn relOut (challengeQueryImpl oracleRoles protocol) ε :=
  Iff.rfl

/-- `OracleVerifier.rbrKnowledgeSoundnessUsing` over the partial transcripts of the oracle
protocol, with the node draw and the node error. -/
theorem rbrKnowledgeSoundnessUsing_iff
    {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    V.rbrKnowledgeSoundnessUsing relIn relOut draw ε ↔
      Interactive.rbrKnowledgeSoundnessUsing oracleRoles protocol relIn
        (fun stmt transcript wit => V.validAcceptance stmt transcript
          {stmtOut | relOut stmt transcript stmtOut wit}) draw ε := by
  refine Iff.trans ?_
    (OracleProtocolSpec.rbrKnowledgeSoundnessPrefixDraw_toPlain_iff protocol _ _
    (PrefixDraw.ofNodes oracleRoles draw) (PrefixError.ofNodes oracleRoles ε)
    (PrefixDraw.ofNodes plainRoles (protocol.plainDrawImpl draw))
    (PrefixError.ofNodes plainRoles fun c => ε c.erase)
    (fun pathPrefix history => OracleProtocolSpec.sampleAt_prefixToPlain draw pathPrefix history
      rfl rfl)
    (fun pathPrefix history => congrArg ε
      (OracleProtocolSpec.erase_spineChallenge_prefixToPlain pathPrefix history rfl rfl)))
  simp only [rbrKnowledgeSoundnessUsing, Verifier.rbrKnowledgeSoundnessUsing,
    Verifier.rbrKnowledgeSoundnessPrefixDraw, toPlain_validAcceptance_ofPlainTranscript]

/-- `OracleVerifier.rbrKnowledgeSoundnessUsing` is
`OracleVerifier.rbrKnowledgeSoundnessPrefixDraw` with the node draw read as a view draw
(`PrefixDraw.ofNodesView`). -/
theorem rbrKnowledgeSoundnessUsing_iff_prefixDraw {WitIn : (StmtIn × inputOracles.Data) → Type}
    {W : (StmtIn × inputOracles.Data) → OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop)
    (relOut : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol) →
      OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞) :
    rbrKnowledgeSoundnessUsing V relIn relOut draw ε ↔
      rbrKnowledgeSoundnessPrefixDraw V relIn relOut
        (PrefixDraw.ofNodesView draw) (PrefixError.ofNodes oracleRoles ε) := by
  rw [rbrKnowledgeSoundnessUsing_iff, rbrKnowledgeSoundnessPrefixDraw_iff,
    PrefixDraw.ofView_ofNodesView]

end OracleVerifier

end Interactive
