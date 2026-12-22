/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.Interactive.Oracle.LiftContext
public import ArkLib.Interactive.Security.Composition.RoundByRoundKnowledge
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeOfSoundness
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree

/-!
# Sending the witness as an oracle (`Choreo.attachWitness`)

Many proof systems start by committing to the witness. The prover sends its witness `w` as an
oracle, and from then on the claim is about the oracle data, with no private witness left. In the
Spartan protocol, the prover sends the R1CS witness this way, and the later steps have witness
`Unit`. This module defines that first step once, as a script that any such protocol can run, and
proves its completeness, its round-by-round soundness and its round-by-round knowledge
soundness.

`Choreo.attachWitness I` has one move: the prover sends its witness `w : Wit` as an oracle with
the query interface `I`. The output statement is the input statement. The output oracles are the
input oracles paired with the sent oracle. Their data is `(d, w)`, where `d` is the input oracle
data. The output witness is `()`.

Let `rel` relate the input claim to the witness, and let `L` be a language of output claims.
Suppose that a claim `(x, (d, w)) ∈ L` gives `rel (x, d) w`. Then the step is knowledge sound
with error `0` from `rel` to `L`. The extractor is straight-line: it reads the witness from the
oracle message of the transcript. When a round-by-round sound script follows the step, the
composition keeps this extractor (`Choreo.attachWitness_bind_extractAlong`).

## Main definitions

* `Choreo.attachWitness`: the script in which the prover sends its witness as an oracle.
* `Choreo.attachWitnessCert`: the knowledge certificate of the script, whose extractor returns the
  sent message.

## Main statements

* `Choreo.eval_attachWitness`: the verifier makes no check and outputs the input statement with
  the oracle data `(d, w)`.
* `Choreo.attachWitness_perfectlyComplete`: perfect completeness from `rel` to `L`.
* `Choreo.attachWitness_rbrKnowledgeSoundnessUsing`: round-by-round knowledge soundness with error
  `0` from `rel` to `L`, with witness `Unit` at the output.
* `Choreo.attachWitness_rbrSoundnessUsing`: round-by-round soundness with error `0`, from the claims
  that have a witness in `rel` to `L`.
* `Choreo.attachWitness_bind_extractAlong`: `attachWitness` followed by a round-by-round sound
  script has a locally bounded knowledge state function whose extractor returns the sent witness.
  Unlike `Choreo.rbrKnowledgeSoundnessUsing_bind`, it certifies the extractor of that state
  function.

## Implementation notes

The output oracles `(M, z)` are the input oracles `M` and the sent oracle `z`. The notation
expands the tuple to `(OracleMap.weaken M).pair (OracleMap.weaken z)` (`OracleMap.pair`), which
moves both handles to the scope after the message. That scope is already
`In.sum (OracleBundle.of Wit I)`, and the paired map is the identity on its data. Writing the
output oracles as a tuple keeps the `output` line in the words of the protocol.
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp
open scoped ENNReal Interactive.Choreo.ProtocolNotation

namespace Choreo

variable {StmtIn : Type} {In : OracleBundle} {Wit : Type}

/-- **Send the witness as an oracle.** The prover sends its witness `z := w` as an oracle with
the query interface `I`. The output statement is the input statement `x`. The output oracles are
the input oracles `M` paired with the sent oracle `z`, and the output witness is `()`. -/
def attachWitness (I : OracleInterface Wit) :
    OracleScript StmtIn In StmtIn (In.sum (OracleBundle.of Wit I))
      (OracleProtocolSpec.oracle Wit I OracleProtocolSpec.done) Wit Unit :=
  protocol
    input x, oracles M, witness w
    prover sends oracle z : Wit using I := w
    output x, oracles (M, z), witness ()

/-- **The verifier of `attachWitness`.** On the input statement `x`, the input oracle data `d`
and the transcript with the sent witness `w`, the verifier makes no check and outputs `x` with the
output oracle data `(d, w)`. -/
@[simp]
theorem eval_attachWitness (I : OracleInterface Wit) (x : StmtIn) (d : In.Data) (w : Wit) :
    (attachWitness I x).eval d ⟨w, ⟨⟩⟩ = ([], x, (d, w)) :=
  rfl

variable {I : OracleInterface Wit} {rel : StmtIn × In.Data → Wit → Prop}
  {L : Set (OracleVerifier.Output StmtIn (In.sum (OracleBundle.of Wit I)))}

/-- **Perfect completeness of `attachWitness`.** Suppose that `rel (x, d) w` implies that the
output claim `(x, (d, w))` is in `L`. Then every honest run on an input claim and witness in `rel`
accepts, and its output claim is in `L`. -/
theorem attachWitness_perfectlyComplete (hrel : ∀ x d w, rel (x, d) w → (x, (d, w)) ∈ L) :
    PerfectlyComplete (attachWitness (StmtIn := StmtIn) (In := In) I) {z | rel z.1 z.2}
      {z | z.1 ∈ L} := by
  rintro stmt w hw obs hobs
  simp only [Choreo.jointRun, attachWitness, withInputOracles, Choreo.jointRunAux_sendOracle,
    Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish, Choreo.liftUnif_pure,
    simulateQ_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
    simulateQ_bind] at hobs
  obtain ⟨_, rfl, _, ⟨_, -, rfl⟩, rfl⟩ := hobs
  exact ⟨rfl, hrel stmt.1 stmt.2 w hw⟩

/-- **The knowledge certificate of `attachWitness`** for the input claim `stmt`. Suppose that an
output claim `(x, (d, w))` in `L` gives `rel (x, d) w`. The tree has one oracle node. Its
extraction map returns the sent message `w`, and the state after the message is
`rel stmt w`. The leaf is valid when the verifier accepts with an output claim in `L`. -/
def attachWitnessCert (I : OracleInterface Wit) {rel : StmtIn × In.Data → Wit → Prop}
    {L : Set (OracleVerifier.Output StmtIn (In.sum (OracleBundle.of Wit I)))}
    (hL : ∀ x d w, (x, (d, w)) ∈ L → rel (x, d) w)
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.oracle Wit I OracleProtocolSpec.done))
      ProbComp)
    (ε : ChallengeNode oracleRoles (OracleProtocolSpec.oracle Wit I OracleProtocolSpec.done) → ℝ≥0∞)
    (stmt : StmtIn × In.Data) :
    RBRKnowledgeCert oracleRoles (OracleProtocolSpec.oracle Wit I OracleProtocolSpec.done) Wit
      (rel stmt)
      (fun _ => Unit)
      (fun tr _ => (oracleVerifier (attachWitness I)).validAcceptance stmt tr {out | out ∈ L})
      draw ε :=
  .ofTree <| .oracle (fun _ => Unit) (fun w _ => rel stmt w) (fun w _ => w) (fun _ _ h => h)
    fun w => .done (fun _ => ()) fun _ hacc =>
      hL stmt.1 stmt.2 w ((oracleVerifier_validAcceptance_iff _ stmt.1 stmt.2 _ _).mp hacc).2

/-- **Round-by-round knowledge soundness of `attachWitness`.** Suppose that an output claim
`(x, (d, w))` in `L` gives `rel (x, d) w`. Then the verifier of `attachWitness` is round-by-round
knowledge sound with error `0`, from `rel` to the relation with witness `Unit` that holds at
`(out, ())` when `out ∈ L`. The extractor reads the witness from the oracle message
(`attachWitnessCert`). -/
theorem attachWitness_rbrKnowledgeSoundnessUsing
    (hL : ∀ x d w, (x, (d, w)) ∈ L → rel (x, d) w)
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.oracle Wit I OracleProtocolSpec.done))
      ProbComp) :
    (oracleVerifier (attachWitness (StmtIn := StmtIn) (In := In) I)).rbrKnowledgeSoundnessUsing
      rel (fun _ _ out (_ : Unit) => out ∈ L) draw 0 :=
  RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _
    (attachWitnessCert I hL draw 0)

/-- **Round-by-round soundness of `attachWitness`.** Suppose that every output claim
`(x, (d, w))` in `L` gives some witness `w'` with `rel (x, d) w'`. Then the verifier of
`attachWitness` is round-by-round sound with error `0`, from the input claims that have some
witness in `rel` to `L`: when no witness exists, no message `w` gives an output claim in `L`. The
hypothesis of `attachWitness_rbrKnowledgeSoundnessUsing`, with `w' = w`, implies this one. -/
theorem attachWitness_rbrSoundnessUsing
    (hL : ∀ x d w, (x, (d, w)) ∈ L → ∃ w', rel (x, d) w')
    (draw : QueryImpl (challengeSpec oracleRoles
      (OracleProtocolSpec.oracle Wit I OracleProtocolSpec.done))
      ProbComp) :
    (oracleVerifier (attachWitness (StmtIn := StmtIn) (In := In) I)).rbrSoundnessUsing
      {stmt | ∃ w, rel stmt w} L draw 0 :=
  RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun stmt hfalse =>
    .oracleKeep fun w => .done fun _ hacc => hfalse
      (hL stmt.1 stmt.2 w ((oracleVerifier_validAcceptance_iff _ stmt.1 stmt.2 _ _).mp hacc).2)

/-! ### The extractor of `attachWitness` followed by a sound script -/

section extractor

variable {Out : OracleBundle} {StmtOut Q : Type} {p : OracleProtocolSpec}

/-- **The extractor of `attachWitness` followed by a sound script.** Let `s` run after
`attachWitness I`, with witness `Unit`, and let its verifier be round-by-round sound from `L` to
`outputLanguage`. Suppose that an output claim `(x, (d, w))` in `L` gives `rel (x, d) w`. Then the
composed verifier has a knowledge state function `F` that is locally bounded with error `0` at the
first step and the errors `ε` of `s` after it. Its extractor returns the witness sent in the first
message: `F.extractAlong stmt tr ()` is `some tr.1` for every transcript `tr`.

`Choreo.rbrKnowledgeSoundnessUsing_bind` proves round-by-round knowledge soundness of the same
composition and says nothing about the extractor. This theorem also states the state function
existentially, and adds an equation for the extractor of that same locally bounded state function.
The proof builds it as `KnowledgeStateFunction.append` of the certificate `attachWitnessCert` and
the knowledge state function of the soundness of `s` (`StateFunction.toKnowledgeStateFunction`),
read at the claim `(x, (d, w))`. -/
theorem attachWitness_bind_extractAlong
    (s : StmtIn → Choreo .oracle (.base (In.sum (OracleBundle.of Wit I))) Out Unit Q StmtOut p)
    {outputLanguage : Set (OracleVerifier.Output StmtOut Out)}
    (hL : ∀ x d w, (x, (d, w)) ∈ L → rel (x, d) w)
    (draw₀ : QueryImpl
      (challengeSpec oracleRoles (OracleProtocolSpec.oracle Wit I OracleProtocolSpec.done))
      ProbComp)
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞}
    (h : (oracleVerifier s).rbrSoundnessUsing L outputLanguage draw ε) :
    ∃ F : KnowledgeStateFunction oracleRoles
        (FreeM.append (OracleProtocolSpec.oracle Wit I OracleProtocolSpec.done) fun _ => p)
        (StmtIn × In.Data) (fun _ _ => Unit) (fun _ => Wit) rel
        (fun stmt tr _ => (oracleVerifier fun x => (attachWitness I x).bind s).validAcceptance
          stmt tr {out | out ∈ outputLanguage}),
      F.LocallyBounded
        ⟨combineDraw oracleRoles (OracleProtocolSpec.oracle Wit I OracleProtocolSpec.done)
          (fun _ => p)
          draw₀ fun _ => draw⟩
        (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles
          (OracleProtocolSpec.oracle Wit I OracleProtocolSpec.done) (fun _ => p) 0 fun _ => ε) ∧
      ∀ stmt tr, F.extractAlong stmt tr () = some tr.1 := by
  obtain ⟨S, hS⟩ := (OracleVerifier.rbrSoundnessUsing_iff _ _ _ _ _).mp h
  let p₁ := OracleProtocolSpec.oracle Wit I OracleProtocolSpec.done
  let F₁ := RBRKnowledgeCert.toKnowledgeStateFunction rel
    (fun stmt tr (_ : Unit) =>
      (oracleVerifier (attachWitness (StmtIn := StmtIn) (In := In) I)).validAcceptance stmt tr
        {out | out ∈ L})
    (attachWitnessCert I hL draw₀ 0)
  let mid : StmtIn × In.Data → OracleTranscript p₁ →
      StmtIn × (In.sum (OracleBundle.of Wit I)).Data :=
    fun stmt tr₁ => (stmt.1, (stmt.2, tr₁.1))
  have hout : ∀ (tr₁ : OracleTranscript p₁) (stmt : StmtIn × In.Data)
      (tr₂ : OracleTranscript p) (u : Unit),
      (oracleVerifier fun x => (attachWitness I x).bind s).validAcceptance stmt
          (Generic.Transcript.append p₁ (fun _ => p) tr₁ tr₂) {out | out ∈ outputLanguage} →
        (oracleVerifier s).validAcceptance (mid stmt tr₁) tr₂ outputLanguage := by
    rintro ⟨w, ⟨⟩⟩ ⟨x, d⟩ tr₂ - hacc
    rw [oracleVerifier_validAcceptance_iff, eval_bind, eval_attachWitness] at hacc
    exact (oracleVerifier_validAcceptance_iff _ _ _ _ _).mpr hacc
  let F₂ : (tr₁ : OracleTranscript p₁) → KnowledgeStateFunction oracleRoles p (StmtIn × In.Data)
      (fun _ _ => Unit) (fun _ => Unit) (fun stmt u => ∃ v : Unit, mid stmt tr₁ ∈ L ∧ v = u)
      (fun stmt tr₂ _ =>
        (oracleVerifier fun x => (attachWitness I x).bind s).validAcceptance stmt
          (Generic.Transcript.append p₁ (fun _ => p) tr₁ tr₂) {out | out ∈ outputLanguage}) :=
    fun tr₁ => S.toKnowledgeStateFunction.comap (fun stmt => mid stmt tr₁) (fun _ u => u)
      (fun _ _ u => u) (fun stmt tr₂ u => hout tr₁ stmt tr₂ u)
  have seam : ∀ tr₁ stmt u, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ u →
      ∃ wit, (F₂ tr₁).extractRoot stmt u = some wit ∧
        (oracleVerifier (attachWitness (StmtIn := StmtIn) (In := In) I)).validAcceptance stmt tr₁
          {out | out ∈ L} := by
    intro tr₁ stmt u hu
    obtain ⟨wit, he, v, hmem, -⟩ := (F₂ tr₁).emptyTranscript stmt u hu
    refine ⟨wit, he, ?_⟩
    obtain ⟨w, ⟨⟩⟩ := tr₁
    exact (oracleVerifier_validAcceptance_iff _ _ _ _ _).mpr ⟨fun _ h => (nomatch h), hmem⟩
  have h₁ : F₁.LocallyBounded draw₀ 0 := fun stmt _ _ pathPrefix hr history =>
    (attachWitnessCert I hL draw₀ 0 stmt).tree.stateAt_challengeBound pathPrefix hr history
  have h₂ : ∀ tr₁, (F₂ tr₁).LocallyBounded draw ε := fun tr₁ stmt =>
    KnowledgeStateFunction.BoundedAtPrefixDraw.comap
      (S.locallyBounded_toKnowledgeStateFunction hS (mid stmt tr₁))
  let F := KnowledgeStateFunction.append (protocol₂ := fun _ => p) (W := fun _ _ => Unit)
    (validOutput := fun stmt tr _ =>
      (oracleVerifier fun x => (attachWitness I x).bind s).validAcceptance stmt tr
        {out | out ∈ outputLanguage}) F₁ F₂ seam
  refine ⟨F, KnowledgeStateFunction.LocallyBounded.append seam h₁ h₂, ?_⟩
  rintro stmt ⟨w, tr₂⟩
  change F.extractAlong stmt (Generic.Transcript.append p₁ (fun _ => p) ⟨w, ⟨⟩⟩ tr₂) () = some w
  rw [KnowledgeStateFunction.extractAlong_append]
  rfl

end extractor

end Choreo

end Interactive
