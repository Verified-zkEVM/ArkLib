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

Round-by-round knowledge soundness is a property of a verifier together with a knowledge state
function (`KnowledgeStateFunction`). The state function carries an intermediate witness at every
prefix and extracts it backwards: the leaf map from an output witness, a step map across each
move, and the root map to an input witness. Both error bounds quantify each fixed prefix before
drawing one challenge. Generic knowledge draws and their local errors may depend on the entire
earlier history; node-indexed draws and errors are specializations.

## Oracle verifiers

`OracleVerifier.rbrKnowledgeSoundness` takes a draw over `viewSig` and reads it through
`PrefixDraw.ofView`, which erases oracle messages from the history before the draw receives it.
Its state function, witness carriers, backward maps and error keep the full prefix. A view draw
may still depend on earlier public messages and challenges, and an effectful draw may use its
ambient handler. A public-coin reading also needs every draw to be a fresh uniform sample; no
definition here assumes that. Node-indexed oracle draws factor through the view
(`OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff`).

## Knowledge states and the literature

`KnowledgeStateFunction` and `rbrKnowledgeSoundness` generalize the knowledge-state formulation of
round-by-round knowledge soundness in [BCFW25] (Definitions 4.1 and 4.2) and [ABF26]
(Appendix A.1):

* The local event puts the existential over the witness after the challenge inside the event on
  the sampled challenge. A challenge is bad if some witness makes the state true after it while
  the step map's image of that witness makes the state false before it.
* The root and leaf laws transport valid witnesses in one direction: a true root state extracts a
  valid input witness, and a valid output witness gives a true leaf state.
* The step map may change witnesses across prover moves as well as across challenges.
* Both papers also bound extraction time. The backward maps here are total functions with no
  computational restriction; `MeasuredExtraction.lean` attaches stage programs and budgets.

[ACFY24] (Section 3.1) calls its own variant without a time bound round-by-round soundness.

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

/-- Intermediate witnesses and backwards extraction at full transcript prefixes.

Every witness carrier may depend on the input statement. Intermediate carriers may also read
all earlier moves, including oracle messages, and output carriers may read the complete
transcript. Statements and all witnesses lie in `Type`; protocol positions keep the move
functor's universe. The root extraction obligation applies within the input promise.
-/
structure KnowledgeStateFunction (s : FreeM P Unit) (S : Type)
    (W : S → Transcript l s → Type) (Win : S → Type) (admissible : S → Prop)
    (relIn : (stmt : S) → Win stmt → Prop)
    (validOutput : (stmt : S) → (tr : Transcript l s) → W stmt tr → Prop) where
  Witness : ∀ (_stmt : S) {t} (sp : Cursor.Spine s t), PartialTranscriptAt l sp → Type
  toFun : ∀ (stmt : S) {t} (sp : Cursor.Spine s t) (history : PartialTranscriptAt l sp),
    Witness stmt sp history → Prop
  extractRoot : ∀ stmt, Witness stmt (.root s) ⟨⟩ → Win stmt
  extractStep : ∀ (stmt : S) {a next} (sp : Cursor.Spine s (.liftBind a next))
    (history : PartialTranscriptAt l sp) (x : Move l a),
    Witness stmt (sp.comp (.down (l.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc l sp history x) → Witness stmt sp history
  extractLeaf : ∀ (stmt : S) (sp : Cursor.Spine s (.pure ⟨⟩)) (history : PartialTranscriptAt l sp),
    W stmt (PartialTranscriptAt.complete l sp history) → Witness stmt sp history
  root : ∀ stmt, admissible stmt → ∀ wit,
    toFun stmt (.root s) ⟨⟩ wit → relIn stmt (extractRoot stmt wit)
  send : ∀ {a next} (sp : Cursor.Spine s (.liftBind a next)) history stmt,
    owner l a = .sender → ∀ x wit,
      toFun stmt (sp.comp (.down (l.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc l sp history x) wit →
      toFun stmt sp history (extractStep stmt sp history x wit)
  leaf : ∀ (sp : Cursor.Spine s (.pure ⟨⟩)) history stmt wit,
    validOutput stmt (PartialTranscriptAt.complete l sp history) wit →
      toFun stmt sp history (extractLeaf stmt sp history wit)

/-- At each receiver prefix, the history-selected challenge defeats backwards extraction with
probability at most that prefix's error, uniformly over later witnesses. -/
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

/-- Knowledge soundness for node-indexed draws and errors, as a prefix specialization. -/
abbrev rbrKnowledgeSoundnessOfNodes {P : PFunctor.{uA, 0}} (l : PFunctor.Lens P rolePoly)
    {S : Type} {Win : S → Type} (s : FreeM P Unit)
    {W : S → Transcript l s → Type} (admissible : S → Prop)
    (relIn : (stmt : S) → Win stmt → Prop)
    (validOutput : (stmt : S) → (tr : Transcript l s) → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec l s) ProbComp) (ε : ChallengeNode l s → ℝ≥0∞) : Prop :=
  rbrKnowledgeSoundness l s admissible relIn validOutput
    (PrefixDraw.ofNodes l draw) (PrefixError.ofNodes l ε)

/-- The plain verifier's default round-by-round knowledge form. The output witness type `W stmt tr`
and the output relation are indexed by the input statement and completed transcript. -/
abbrev Verifier.rbrKnowledgeSoundness {ι σ : Type} {S : Type} {Win : S → Type}
    {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}
    {W : S → Transcript plainSig s → Type} (V : Verifier ambient s S T)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (admissible : S → Prop) (relIn : (stmt : S) → Win stmt → Prop)
    (relOut : (stmt : S) → (tr : Transcript plainSig s) → T tr.path → W
    stmt tr → Prop)
    (draw : PrefixDraw plainSig ProbComp s)
    (ε : PrefixError plainSig s) : Prop :=
  Interactive.rbrKnowledgeSoundness plainSig s admissible relIn
    (fun stmt tr wit => V.validAcceptance impl stmt tr (fun t => relOut stmt tr t wit)) draw ε

/-- Node-indexed knowledge soundness is the shared prefix predicate ignoring history. -/
abbrev Verifier.rbrKnowledgeSoundnessOfNodes {ι σ : Type} {S : Type} {Win : S → Type}
    {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}
    {W : S → Transcript plainSig s → Type} (V : Verifier ambient s S T)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (admissible : S → Prop) (relIn : (stmt : S) → Win stmt → Prop)
    (relOut : (stmt : S) → (tr : Transcript plainSig s) → T tr.path → W
    stmt tr → Prop)
    (draw : QueryImpl (challengeSpec plainSig s) ProbComp)
    (ε : ChallengeNode plainSig s → ℝ≥0∞) : Prop :=
  Verifier.rbrKnowledgeSoundness V impl admissible relIn relOut
    (PrefixDraw.ofNodes plainSig draw) (PrefixError.ofNodes plainSig ε)

namespace OracleVerifier
variable {ι σ : Type} {S : Type} {ambient : OracleSpec ι} {s : OracleProtocol}
  {T : Path s → Type} {inputs : OracleBundle}
  {outputs : Path s → OracleBundle}

/-- Worst-case-per-prefix oracle knowledge. The challenge draw reads only the verifier's view
of each prefix (`PrefixDraw.ofView`): public messages, challenges and a marker for each oracle
message. The state function, its witness carriers and backward maps, and the error read the full
prefix, oracle messages included. The output witness type `W stmt tr` and the output relation are
indexed by the input statement, including its oracle data, and the completed transcript. -/
abbrev rbrKnowledgeSoundness {Win : (S × inputs.Data) → Type}
    {W : (S × inputs.Data) → Transcript oracleSig s → Type}
    (V : OracleVerifier ambient s S T inputs outputs)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (admissible : S × inputs.Data → Prop) (relIn : (stmt : S × inputs.Data) → Win stmt → Prop)
    (relOut : (stmt : S × inputs.Data) → (tr : Transcript oracleSig s) →
      OracleVerifier.Output T outputs tr.path → W stmt tr → Prop)
    (draw : PrefixDraw viewSig ProbComp s)
    (ε : PrefixError oracleSig s) : Prop :=
  Interactive.rbrKnowledgeSoundness oracleSig s admissible relIn
    (fun stmt tr wit => V.validAcceptance impl stmt tr (fun t => relOut stmt tr t wit))
    (PrefixDraw.ofView draw) ε

/-- Node-indexed knowledge soundness is the shared prefix predicate ignoring history. A node
draw factors through the verifier's view (`rbrKnowledgeSoundnessOfNodes_iff`). -/
abbrev rbrKnowledgeSoundnessOfNodes {Win : (S × inputs.Data) → Type}
    {W : (S × inputs.Data) → Transcript oracleSig s → Type}
    (V : OracleVerifier ambient s S T inputs outputs)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (admissible : S × inputs.Data → Prop) (relIn : (stmt : S × inputs.Data) → Win stmt → Prop)
    (relOut : (stmt : S × inputs.Data) → (tr : Transcript oracleSig s) →
      OracleVerifier.Output T outputs tr.path → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleSig s) ProbComp)
    (ε : ChallengeNode oracleSig s → ℝ≥0∞) : Prop :=
  Interactive.rbrKnowledgeSoundness oracleSig s admissible relIn
    (fun stmt tr wit => V.validAcceptance impl stmt tr (fun t => relOut stmt tr t wit))
    (PrefixDraw.ofNodes oracleSig draw) (PrefixError.ofNodes oracleSig ε)

/-- Node-indexed oracle knowledge is view-restricted knowledge at the node draw read through
the view. -/
theorem rbrKnowledgeSoundnessOfNodes_iff {Win : (S × inputs.Data) → Type}
    {W : (S × inputs.Data) → Transcript oracleSig s → Type}
    (V : OracleVerifier ambient s S T inputs outputs)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (admissible : S × inputs.Data → Prop) (relIn : (stmt : S × inputs.Data) → Win stmt → Prop)
    (relOut : (stmt : S × inputs.Data) → (tr : Transcript oracleSig s) →
      OracleVerifier.Output T outputs tr.path → W stmt tr → Prop)
    (draw : QueryImpl (challengeSpec oracleSig s) ProbComp)
    (ε : ChallengeNode oracleSig s → ℝ≥0∞) :
    rbrKnowledgeSoundnessOfNodes V impl admissible relIn relOut draw ε ↔
      rbrKnowledgeSoundness V impl admissible relIn relOut
        (PrefixDraw.ofNodesView draw) (PrefixError.ofNodes oracleSig ε) := by
  rw [rbrKnowledgeSoundness, PrefixDraw.ofView_ofNodesView]

end OracleVerifier

end Interactive
