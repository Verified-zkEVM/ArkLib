/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.Interactive.Oracle.LiftContext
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
oracle message of the transcript.

## Main definitions

* `Choreo.attachWitness`: the script in which the prover sends its witness as an oracle.
* `Choreo.attachWitnessCert`: the knowledge certificate of the script, whose extractor returns the
  sent message.

## Main statements

* `Choreo.eval_attachWitness`: the verifier makes no check and outputs the input statement with
  the oracle data `(d, w)`.
* `Choreo.attachWitness_perfectlyComplete`: perfect completeness from `rel` to `L`.
* `Choreo.attachWitness_rbrKnowledgeSoundness`: round-by-round knowledge soundness with error `0`
  from `rel` to `L`, with witness `Unit` at the output.
* `Choreo.attachWitness_rbrSoundness`: round-by-round soundness with error `0`, from the claims
  that have a witness in `rel` to `L`.

## Implementation notes

The output oracles `M.weaken.pair z` pair the input oracles `M`, moved to the scope after the
message, with the handle `z` of the sent oracle (`OracleMap.pair`). The oracle scope after the
message is already `In.sum (OracleBundle.of Wit I)`, and the paired map is the identity on its
data. Writing it as a pair keeps the `output` line in the words of the protocol.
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
      (OracleProtocol.oracle Wit I OracleProtocol.done) Wit Unit :=
  protocol
    input x, oracles M, witness w
    prover sends oracle z : Wit using I := w
    output x, oracles M.weaken.pair z, witness ()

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
    (draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.oracle Wit I OracleProtocol.done))
      ProbComp)
    (ε : ChallengeNode oracleRoles (OracleProtocol.oracle Wit I OracleProtocol.done) → ℝ≥0∞)
    (stmt : StmtIn × In.Data) :
    RBRKnowledgeCert oracleRoles (OracleProtocol.oracle Wit I OracleProtocol.done) Wit (rel stmt)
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
theorem attachWitness_rbrKnowledgeSoundness
    (hL : ∀ x d w, (x, (d, w)) ∈ L → rel (x, d) w)
    (draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.oracle Wit I OracleProtocol.done))
      ProbComp) :
    (oracleVerifier (attachWitness (StmtIn := StmtIn) (In := In) I)).rbrKnowledgeSoundnessOfNodes
      rel (fun _ _ out (_ : Unit) => out ∈ L) draw 0 :=
  RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessOfNodes _ _ _ _ _
    (attachWitnessCert I hL draw 0)

/-- **Round-by-round soundness of `attachWitness`.** Suppose that an output claim `(x, (d, w))`
in `L` gives `rel (x, d) w`. Then the verifier of `attachWitness` is round-by-round sound with
error `0`, from the input claims that have some witness in `rel` to `L`: when no witness exists,
no message `w` gives an output claim in `L`. -/
theorem attachWitness_rbrSoundness
    (hL : ∀ x d w, (x, (d, w)) ∈ L → rel (x, d) w)
    (draw : QueryImpl (challengeSpec oracleRoles (OracleProtocol.oracle Wit I OracleProtocol.done))
      ProbComp) :
    (oracleVerifier (attachWitness (StmtIn := StmtIn) (In := In) I)).rbrSoundness
      {stmt | ∃ w, rel stmt w} L draw 0 :=
  RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun stmt hfalse =>
    .oracleKeep fun w => .done fun _ hacc => hfalse
      ⟨w, hL stmt.1 stmt.2 w ((oracleVerifier_validAcceptance_iff _ stmt.1 stmt.2 _ _).mp hacc).2⟩

end Choreo

end Interactive
