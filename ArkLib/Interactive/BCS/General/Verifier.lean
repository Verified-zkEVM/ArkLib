/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.Compiler
public import ArkLib.Interactive.BCS.General.Replay

/-!
# The verifier compiled by general BCS

The compiled verifier splits its view into the source view, the views of the commit phases, the
claims and the view of the opening phase (`parseView`). It then works in two steps.

1. **Replay.** It runs the source verifier on the source view and answers the queries to committed
   oracle messages from the claims (`checkedReplay`). This step makes no ambient query.
2. **Opening phase.** If the replay accepts, it runs the verifier of the opening phase, which checks
   that the claims are true.

It accepts with the output of the source verifier if both steps accept. This is the verifier of
[ChiesaYogev2024, Construction 24.1.1] for commit plans that may keep oracle messages and for
commitments that may be interactive.

## Main definitions

* `verifier s phase V`: the verifier of `protocolWith s phase` for the source verifier `V`.
* `ParsedView s phase`, `parseView`: the parts of a compiled view.
* `replayRoute`, `openingRoute`: the oracles of the two steps, as oracle maps from the oracles of
  the compiled protocol.

## Main statements

* `verifier_verifyWith`: with its oracle queries answered, the decision of the compiled verifier is
  the replay followed by the decision of the opening phase. The replay makes no ambient query.

## Implementation notes

The compiled verifier is an `AmbientOracleVerifier`. Its input oracles are the input oracles of the
source protocol, and its oracle messages are the kept source messages and the oracle messages of the
commit phases and the opening phase. `route` supplies the oracles that the replay and the opening
phase query. If nothing is kept and no commitment sends an oracle message,
`AmbientOracleVerifier.toPlain` is a plain verifier over `ambient` that reads the input oracles in
the clear, as in `BCS.verifier`.

The compiled verifier has no output oracles, and the source verifier is assumed to have none.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive.BCS.General

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec} {S T : Type}
  {B : OracleBundle}

/-- What follows the commit phases in the compiled protocol: one public message with the claims, and
the opening protocol for these claims. -/
@[reducible]
def claimsThenOpening (s : CommitPlan ambient p) (phase : OpeningPhase s) (r : Path p)
    (commitments : Commitments s r) : OracleProtocolSpec :=
  .message (Claims s r) (phase.spec r commitments)

/-- The parts of a view of the compiled protocol `protocolWith s phase`. -/
structure ParsedView (s : CommitPlan ambient p) (phase : OpeningPhase s) where
  /-- The view of the source protocol. -/
  source : ViewTranscript p
  /-- The views of the commit phases, one for each oracle message on the source path. -/
  commitmentViews : CommitmentViews s source.path
  /-- The claims of the prover about the committed oracle messages. -/
  claims : Claims s source.path
  /-- The view of the opening phase. -/
  opening : ViewTranscript (phase.spec source.path commitmentViews.toCommitments claims)

variable (s : CommitPlan ambient p) (phase : OpeningPhase s)

/-- Split a view of the compiled protocol into its parts. It assumes nothing about the prover. -/
def parseView (v : ViewTranscript (protocolWith s phase)) : ParsedView s phase :=
  let parsed := parse s (claimsThenOpening s phase) v
  ⟨parsed.1, parsed.2.1, parsed.2.2.1, parsed.2.2.2⟩

/-- The oracles of the replay: the input oracles and the oracles that stand for the source oracle
messages (`commitmentOracles`). The compiled verifier reaches them through `route`. -/
def replayRoute (B : OracleBundle) (v : ViewTranscript (protocolWith s phase)) :
    OracleMap (pathBundle B (protocolWith s phase) v.path)
      (B.sum (commitmentOracles s (parseView s phase v).source.path
        (parseView s phase v).commitmentViews.toCommitments)) :=
  (OracleMap.id B).par ((OracleMap.fst _ _).comp (route s (claimsThenOpening s phase) v))

/-- The oracles of the opening phase: the oracles that stand for the source oracle messages, as its
input oracles, and its own oracle messages. The compiled verifier reaches them through `route`. -/
def openingRoute (B : OracleBundle) (v : ViewTranscript (protocolWith s phase)) :
    OracleMap (pathBundle B (protocolWith s phase) v.path)
      (pathBundle (commitmentOracles s (parseView s phase v).source.path
        (parseView s phase v).commitmentViews.toCommitments)
        (phase.spec _ _ (parseView s phase v).claims) (parseView s phase v).opening.path) :=
  (route s (claimsThenOpening s phase) v).comp (OracleMap.snd B _)

/-- The verifier of the compiled protocol `protocolWith s phase` for the source verifier `V`. It
replays `V` on the claims. If the replay accepts, it runs the verifier of the opening phase, and it
accepts with the output of `V` if that verifier accepts. If the replay rejects, it rejects without
an ambient query. -/
def verifier (V : OracleVerifier p S T B .empty) :
    AmbientOracleVerifier ambient (protocolWith s phase) S T B .empty where
  verify stmt v := OptionT.mk do
    let parsed := parseView s phase v
    let replayed ← liftCompRight (simulateQ (replayRoute s phase B v).impl
      (checkedReplay s V stmt parsed.source parsed.commitmentViews.toCommitments
        parsed.claims).run)
    match replayed with
    | none => pure none
    | some out =>
      let accepted ← simulateQ ((openingRoute s phase B v).implWithAmbient ambient)
        ((phase.verifier parsed.source.path parsed.commitmentViews parsed.claims).verify ⟨⟩
          parsed.opening).run
      return accepted.map fun _ => out
  outputMap _ _ := OracleMap.toEmpty _

/-- With its queries to the input oracles and the oracle messages answered from `data`, the compiled
verifier first computes the replay, which is a value, and then runs the verifier of the opening
phase. Only the opening phase makes ambient queries, so a rejected replay makes none. -/
theorem verifier_verifyWith (V : OracleVerifier p S T B .empty) (stmt : S)
    (v : ViewTranscript (protocolWith s phase))
    (data : (pathBundle B (protocolWith s phase) v.path).Data) :
    let parsed := parseView s phase v
    let commitments := parsed.commitmentViews.toCommitments
    (verifier s phase V).verifyWith stmt v data = OptionT.mk
      (match (simulateQ ((B.sum (commitmentOracles s parsed.source.path commitments)).answer
          ((replayRoute s phase B v).f data))
          (checkedReplay s V stmt parsed.source commitments parsed.claims).run :
            Id (Option T)) with
        | none => pure none
        | some out => Option.map (fun _ => out) <$>
          ((phase.verifier parsed.source.path parsed.commitmentViews parsed.claims).verifyWith ⟨⟩
            parsed.opening ((openingRoute s phase B v).f data)).run) := by
  intro parsed commitments
  refine congrArg OptionT.mk ?_
  rw [verifier, OptionT.run_mk, simulateQ_bind,
    OracleBundle.simulateQ_answerWithAmbient_liftCompRight, (replayRoute s phase B v).simulate_eq]
  refine (LawfulMonad.pure_bind _ _).trans ?_
  split
  · rename_i h
    erw [h]
    rfl
  · rename_i h
    erw [h]
    refine (simulateQ_bind _ _ _).trans ?_
    dsimp only
    rw [map_eq_pure_bind, OracleMap.simulateQ_implWithAmbient]
    exact bind_congr fun _ => simulateQ_pure _ _

end Interactive.BCS.General
