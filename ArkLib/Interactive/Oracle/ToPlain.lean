/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.Verifier

/-!
# Oracle protocols as plain protocols

An oracle verifier never reads an oracle message, but the full transcript of a run records every
oracle message. Replacing each oracle message by a public message of the same type therefore turns
an oracle protocol into a plain protocol with the same full transcripts, and an oracle verifier
into a plain verifier of that protocol. The oracle verifier queries only the input oracles and
the oracle messages, which the plain verifier answers from its input and the transcript, so the
plain verifier queries no oracle: it lives over the empty spec `[]ₒ`. Non-adaptive soundness, valid
acceptance, non-adaptive knowledge soundness and the round-by-round notions of an oracle verifier
are defined as the plain notions of its translation (`Security/Soundness.lean`).
`Security/ExtractorToPlain.lean` relates the extraction games of the two verifiers.

* `OracleProtocolSpec.toPlain` turns each oracle message `oracle X I rest` into the public message
  `message X fun _ => rest`. Its value does not select the rest of the protocol, as before.
* `OracleProtocolSpec.transcriptEquiv` identifies the full transcripts of `protocol` with the
  transcripts of `protocol.toPlain`.
* `OracleProtocolSpec.focalToPlain` and `OracleProtocolSpec.focalOfPlain` translate prover
  strategies in both directions. `run_focalToPlain` and `run_focalOfPlain` show that a run against
  the sampler gives the same transcripts. `OracleProtocolSpec.classicalProverToPlain` and
  `OracleProtocolSpec.classicalProverOfPlain` translate the classical provers, which draw private
  coins.
* `ChallengeNode.erase` sends a challenge node of `protocol.toPlain` to the challenge node of
  `protocol` it comes from. It forgets the values of earlier oracle messages, so it is not
  injective: an oracle message of type `Bool` followed by a challenge has one oracle challenge
  node and two plain ones. `OracleProtocolSpec.plainDraw` draws the challenge at a plain node with
  the oracle draw at its erased node.
* `OracleVerifier.toPlain` is the plain verifier of `protocol.toPlain` that decides like the oracle
  verifier on the input statement paired with the input oracle data. It answers the queries to the
  input oracles and to the oracle messages from that data and from the transcript.
* `OracleVerifier.map_simulateQ_runWithCoins_toPlain` and
  `OracleVerifier.map_run_classicalProverOfPlain` show that the classical run of `V.toPlain` is
  the run of `V`, once `OracleProtocolSpec.routeChallenges` sends each challenge query of the plain
  run to the oracle challenge query at its erased node.

## Main definitions

* `OracleProtocolSpec.toPlain`, `OracleProtocolSpec.toPlainTranscript`,
  `OracleProtocolSpec.ofPlainTranscript`, `OracleProtocolSpec.transcriptEquiv`.
* `OracleProtocolSpec.eraseNode`, `ChallengeNode.erase`, `OracleProtocolSpec.plainDraw`,
  `OracleProtocolSpec.plainDrawImpl`, `OracleProtocolSpec.routeChallenges`.
* `OracleProtocolSpec.focalToPlain`, `OracleProtocolSpec.focalOfPlain`,
  `OracleProtocolSpec.classicalProverToPlain`, `OracleProtocolSpec.classicalProverOfPlain`,
  `OracleProtocolSpec.ofPlainOutcome`.
* `ProtocolSpec.toOracle`, `ProtocolSpec.toOracleTranscript`, `ProtocolSpec.ofOracleTranscript`,
  `ProtocolSpec.toPlain_toOracle`: embed a plain protocol into `OracleProtocolSpec` with zero oracle
  moves.
* `OracleVerifier.decisionOn`, `OracleVerifier.toPlain`.
-/

@[expose] public section

universe v v'

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

namespace OracleProtocolSpec

/-! ### The plain protocol -/

/-- The plain protocol of an oracle protocol: each oracle message of type `X` becomes a public
message of type `X` whose value does not select the rest of the protocol. Public messages and
challenges stay as they are. -/
def toPlain : OracleProtocolSpec → ProtocolSpec
  | .pure u => .pure u
  | .liftBind (.message X) next => .liftBind (.message X) fun x => toPlain (next x)
  | .liftBind (.challenge C) next => .liftBind (.challenge C) fun _ => toPlain (next ⟨⟩)
  | .liftBind (.oracle X _) next => .liftBind (.message X) fun _ => toPlain (next ⟨⟩)

@[simp]
theorem toPlain_done : done.toPlain = ProtocolSpec.done := rfl

@[simp]
theorem toPlain_message (X : Type) (rest : X → OracleProtocolSpec) :
    (message X rest).toPlain = ProtocolSpec.message X fun x => (rest x).toPlain := rfl

@[simp]
theorem toPlain_oracle (X : Type) (I : OracleInterface X) (rest : OracleProtocolSpec) :
    (oracle X I rest).toPlain = ProtocolSpec.message X fun _ => rest.toPlain := rfl

@[simp]
theorem toPlain_challenge (C : Type) (rest : OracleProtocolSpec) :
    (challenge C rest).toPlain = ProtocolSpec.challenge C rest.toPlain := rfl

/-! ### Transcripts -/

/-- A full transcript of `protocol` as a transcript of `protocol.toPlain`. Each move keeps its
value. -/
def toPlainTranscript : (protocol : OracleProtocolSpec) → OracleTranscript protocol →
    Transcript protocol.toPlain
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, ⟨x, tr⟩ => ⟨x, toPlainTranscript (next x) tr⟩
  | .liftBind (.challenge _) next, ⟨c, tr⟩ => ⟨c, toPlainTranscript (next ⟨⟩) tr⟩
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ => ⟨x, toPlainTranscript (next ⟨⟩) tr⟩

/-- A transcript of `protocol.toPlain` as a full transcript of `protocol`. Each move keeps its
value. -/
def ofPlainTranscript : (protocol : OracleProtocolSpec) → Transcript protocol.toPlain →
    OracleTranscript protocol
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, ⟨x, tr⟩ => ⟨x, ofPlainTranscript (next x) tr⟩
  | .liftBind (.challenge _) next, ⟨c, tr⟩ => ⟨c, ofPlainTranscript (next ⟨⟩) tr⟩
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ => ⟨x, ofPlainTranscript (next ⟨⟩) tr⟩

@[simp]
theorem ofPlainTranscript_toPlainTranscript : (protocol : OracleProtocolSpec) →
    (tr : OracleTranscript protocol) →
    ofPlainTranscript protocol (toPlainTranscript protocol tr) = tr
  | .pure _, ⟨⟩ => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
    congrArg (Sigma.mk x) (ofPlainTranscript_toPlainTranscript (next x) tr)
  | .liftBind (.challenge _) next, ⟨c, tr⟩ =>
    congrArg (Sigma.mk c) (ofPlainTranscript_toPlainTranscript (next ⟨⟩) tr)
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ =>
    congrArg (Sigma.mk x) (ofPlainTranscript_toPlainTranscript (next ⟨⟩) tr)

@[simp]
theorem toPlainTranscript_ofPlainTranscript : (protocol : OracleProtocolSpec) →
    (tr : Transcript protocol.toPlain) →
    toPlainTranscript protocol (ofPlainTranscript protocol tr) = tr
  | .pure _, ⟨⟩ => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
    congrArg (Sigma.mk x) (toPlainTranscript_ofPlainTranscript (next x) tr)
  | .liftBind (.challenge _) next, ⟨c, tr⟩ =>
    congrArg (Sigma.mk c) (toPlainTranscript_ofPlainTranscript (next ⟨⟩) tr)
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ =>
    congrArg (Sigma.mk x) (toPlainTranscript_ofPlainTranscript (next ⟨⟩) tr)

/-- The full transcripts of an oracle protocol are the transcripts of its plain protocol. -/
def transcriptEquiv (protocol : OracleProtocolSpec) :
    OracleTranscript protocol ≃ Transcript protocol.toPlain where
  toFun := toPlainTranscript protocol
  invFun := ofPlainTranscript protocol
  left_inv := ofPlainTranscript_toPlainTranscript protocol
  right_inv := toPlainTranscript_ofPlainTranscript protocol

/-! ### Challenge nodes -/

/-- The node of `protocol` that a node of `protocol.toPlain` comes from. A node of the plain
protocol below a former oracle message records the message's value, and the oracle node records
only the marker, so this map forgets that value. -/
def eraseNode : (protocol : OracleProtocolSpec) → Node protocol.toPlain → Node protocol
  | .pure _, n => n.elim
  | .liftBind (.message _) _, .inl u => .inl u
  | .liftBind (.message _) next, .inr ⟨x, n⟩ => .inr ⟨x, eraseNode (next x) n⟩
  | .liftBind (.challenge _) _, .inl u => .inl u
  | .liftBind (.challenge _) next, .inr ⟨_, n⟩ => .inr ⟨⟨⟩, eraseNode (next ⟨⟩) n⟩
  | .liftBind (.oracle _ _) _, .inl u => .inl u
  | .liftBind (.oracle _ _) next, .inr ⟨_, n⟩ => .inr ⟨⟨⟩, eraseNode (next ⟨⟩) n⟩

/-- A node and its erased node have the same owner. -/
theorem owner_position_eraseNode : (protocol : OracleProtocolSpec) → (n : Node protocol.toPlain) →
    owner oracleRoles ((eraseNode protocol n).position protocol) =
      owner plainRoles (n.position protocol.toPlain)
  | .pure _, n => n.elim
  | .liftBind (.message _) _, .inl _ => rfl
  | .liftBind (.message _) next, .inr ⟨x, n⟩ => owner_position_eraseNode (next x) n
  | .liftBind (.challenge _) _, .inl _ => rfl
  | .liftBind (.challenge _) next, .inr ⟨_, n⟩ => owner_position_eraseNode (next ⟨⟩) n
  | .liftBind (.oracle _ _) _, .inl _ => rfl
  | .liftBind (.oracle _ _) next, .inr ⟨_, n⟩ => owner_position_eraseNode (next ⟨⟩) n

end OracleProtocolSpec

/-! ### Embedding plain protocols into oracle protocols -/

namespace ProtocolSpec

/-- Embed a plain `ProtocolSpec` into `OracleProtocolSpec` with zero `.oracle` moves. -/
def toOracle : ProtocolSpec → OracleProtocolSpec
  | .pure u => .pure u
  | .liftBind (.message X) next => .liftBind (.message X) fun x => toOracle (next x)
  | .liftBind (.challenge C) next => .liftBind (.challenge C) fun _ => toOracle (next ⟨⟩)

@[simp] theorem toOracle_done : toOracle ProtocolSpec.done = OracleProtocolSpec.done := rfl

@[simp] theorem toOracle_message (X : Type) (rest : X → ProtocolSpec) :
    toOracle (ProtocolSpec.message X rest) = OracleProtocolSpec.message X fun x => toOracle
      (rest x) := rfl

@[simp] theorem toOracle_challenge (C : Type) (rest : ProtocolSpec) :
    toOracle (ProtocolSpec.challenge C rest) = OracleProtocolSpec.challenge C (toOracle rest) := rfl

/-- Erasing `p.toOracle` recovers `p`. -/
@[simp] theorem toPlain_toOracle : (p : ProtocolSpec) → (toOracle p).toPlain = p
  | .pure () => rfl
  | .liftBind (.message _) next =>
      congrArg (ProtocolSpec.message _) (funext fun x => toPlain_toOracle (next x))
  | .liftBind (.challenge C) next => by
      simp only [toOracle, OracleProtocolSpec.toPlain]
      congr 1
      funext u
      cases u
      exact toPlain_toOracle (next _)

/-- Map a transcript of `p` to an `OracleTranscript p.toOracle`. -/
def toOracleTranscript : (p : ProtocolSpec) → Transcript p → OracleTranscript (toOracle p)
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, ⟨x, tr⟩ => ⟨x, toOracleTranscript (next x) tr⟩
  | .liftBind (.challenge _) next, ⟨c, tr⟩ => ⟨c, toOracleTranscript (next ⟨⟩) tr⟩

/-- Map an `OracleTranscript p.toOracle` back to a plain `Transcript p`. -/
def ofOracleTranscript : (p : ProtocolSpec) → OracleTranscript (toOracle p) → Transcript p
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, ⟨x, tr⟩ => ⟨x, ofOracleTranscript (next x) tr⟩
  | .liftBind (.challenge _) next, ⟨c, tr⟩ => ⟨c, ofOracleTranscript (next ⟨⟩) tr⟩

@[simp] theorem ofOracleTranscript_toOracleTranscript : (p : ProtocolSpec) → (tr : Transcript p) →
    ofOracleTranscript p (toOracleTranscript p tr) = tr
  | .pure _, ⟨⟩ => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
      congrArg (Sigma.mk x) (ofOracleTranscript_toOracleTranscript (next x) tr)
  | .liftBind (.challenge _) next, ⟨c, tr⟩ =>
      congrArg (Sigma.mk c) (ofOracleTranscript_toOracleTranscript (next ⟨⟩) tr)

@[simp] theorem toOracleTranscript_ofOracleTranscript : (p : ProtocolSpec) →
    (tr : OracleTranscript (toOracle p)) →
    toOracleTranscript p (ofOracleTranscript p tr) = tr
  | .pure _, ⟨⟩ => rfl
  | .liftBind (.message _) next, ⟨x, tr⟩ =>
      congrArg (Sigma.mk x) (toOracleTranscript_ofOracleTranscript (next x) tr)
  | .liftBind (.challenge _) next, ⟨c, tr⟩ =>
      congrArg (Sigma.mk c) (toOracleTranscript_ofOracleTranscript (next ⟨⟩) tr)

end ProtocolSpec

/-- The challenge node of the oracle protocol `protocol` that a challenge node of
`protocol.toPlain` comes from. It forgets the values of the oracle messages before the node. -/
def ChallengeNode.erase {protocol : OracleProtocolSpec}
    (c : ChallengeNode plainRoles protocol.toPlain) : ChallengeNode oracleRoles protocol :=
  ⟨OracleProtocolSpec.eraseNode protocol c.val,
    (OracleProtocolSpec.owner_position_eraseNode protocol c.val).trans c.property⟩

namespace OracleProtocolSpec

/-- The challenge draws of `protocol.toPlain` given by the draws `draw` of `protocol`: the draw at
a plain challenge node is the draw at its erased node (`ChallengeNode.erase`). -/
def plainDraw {m : Type → Type v} : (protocol : OracleProtocolSpec) →
    ((c : ChallengeNode oracleRoles protocol) → m (challengeSpec oracleRoles protocol c)) →
    (c : ChallengeNode plainRoles protocol.toPlain) →
      m (challengeSpec plainRoles protocol.toPlain c)
  | .pure _, _, c => c.val.elim
  | .liftBind (.message _) _, _, ⟨.inl _, h⟩ => nomatch h
  | .liftBind (.message _) next, draw, ⟨.inr ⟨x, n⟩, h⟩ =>
    plainDraw (next x) (fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩) ⟨n, h⟩
  | .liftBind (.challenge _) _, draw, ⟨.inl _, _⟩ => draw ⟨.inl ⟨⟩, rfl⟩
  | .liftBind (.challenge _) next, draw, ⟨.inr ⟨_, n⟩, h⟩ =>
    plainDraw (next ⟨⟩) (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩) ⟨n, h⟩
  | .liftBind (.oracle _ _) _, _, ⟨.inl _, h⟩ => nomatch h
  | .liftBind (.oracle _ _) next, draw, ⟨.inr ⟨_, n⟩, h⟩ =>
    plainDraw (next ⟨⟩) (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩) ⟨n, h⟩

/-- `plainDraw` for a query implementation of the challenge oracle. -/
def plainDrawImpl {m : Type → Type v} (protocol : OracleProtocolSpec)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) m) :
    QueryImpl (challengeSpec plainRoles protocol.toPlain) m :=
  ⟨plainDraw protocol fun c => draw c⟩

/-- Answer the queries of a run of `protocol.toPlain` with the challenge oracle of a run of
`protocol`. The plain verifier `OracleVerifier.toPlain` lives over the empty spec `[]ₒ`, which has
no query, and the challenge query at a plain node becomes the challenge query at its erased node. -/
def routeChallenges (protocol : OracleProtocolSpec) :
    QueryImpl (([]ₒ : OracleSpec PEmpty.{1}) + challengeSpec plainRoles protocol.toPlain)
      (OracleComp (challengeSpec oracleRoles protocol)) :=
  ⟨fun
    | .inl q => PEmpty.elim q
    | .inr c => plainDraw protocol
        (fun c => liftM ((challengeSpec oracleRoles protocol).query c)) c⟩

/-! ### Prover strategies -/

/-- A prover strategy of `protocol` as a prover strategy of `protocol.toPlain`. It makes the same
moves, and its output after a plain transcript is its output after the full transcript with the
same moves. -/
def focalToPlain {m : Type → Type} [Functor m] : (protocol : OracleProtocolSpec) →
    {Out : OracleTranscript protocol → Type} →
    Focal oracleRoles m protocol Out →
    Focal plainRoles m protocol.toPlain (fun tr => Out (ofPlainTranscript protocol tr))
  | .pure _, _, prover => prover
  | .liftBind (.message _) next, _, prover =>
    (fun v => ⟨v.1, focalToPlain (next v.1) v.2⟩) <$> prover
  | .liftBind (.challenge _) next, _, prover =>
    (fun f c => focalToPlain (next ⟨⟩) (f c)) <$> prover
  | .liftBind (.oracle _ _) next, _, prover =>
    (fun v => ⟨v.1, focalToPlain (next ⟨⟩) v.2⟩) <$> prover

/-- A prover strategy of `protocol.toPlain` as a prover strategy of `protocol`. It makes the same
moves, and its output after a full transcript is its output after the plain transcript with the
same moves. -/
def focalOfPlain {m : Type → Type} [Functor m] : (protocol : OracleProtocolSpec) →
    {Out : Transcript protocol.toPlain → Type} →
    Focal plainRoles m protocol.toPlain Out →
    Focal oracleRoles m protocol (fun tr => Out (toPlainTranscript protocol tr))
  | .pure _, _, prover => prover
  | .liftBind (.message _) next, _, prover =>
    (fun v => ⟨v.1, focalOfPlain (next v.1) v.2⟩) <$> prover
  | .liftBind (.challenge _) next, _, prover =>
    (fun f c => focalOfPlain (next ⟨⟩) (f c)) <$> prover
  | .liftBind (.oracle _ _) next, _, prover =>
    (fun v => ⟨v.1, focalOfPlain (next ⟨⟩) v.2⟩) <$> prover

/-- Answering the queries of `focalToPlain` answers the queries of the oracle prover. -/
theorem simulate_focalToPlain {ι : Type} {spec : OracleSpec ι} {n : Type → Type} [Monad n]
    [LawfulMonad n] (impl : QueryImpl spec n) : (protocol : OracleProtocolSpec) →
    {Out : OracleTranscript protocol → Type} →
    (prover : OracleProverStrategy spec protocol Out) →
    Generic.ProverStrategy.simulate impl (focalToPlain protocol prover) =
      focalToPlain protocol (Generic.ProverStrategy.simulate impl prover)
  | .pure _, _, _ => rfl
  | .liftBind (.message X) next, _, prover => by
    refine (Generic.ProverStrategy.simulate_node (roles := plainRoles) impl (.message X)
      (fun x => toPlain (next x)) _).trans ?_
    refine Eq.trans ?_ (congrArg (focalToPlain _)
      (Generic.ProverStrategy.simulate_node (roles := oracleRoles) impl
        (.message X) next prover)).symm
    rw [focalToPlain, focalToPlain]
    refine (congrArg (_ <$> ·) (simulateQ_map (impl := impl) prover _)).trans ?_
    refine (Functor.map_map _ _ _).trans (Eq.trans ?_ (Functor.map_map _ _ _).symm)
    refine congrArg (· <$> simulateQ impl prover) (funext fun v => ?_)
    exact congrArg (Sigma.mk v.1) (simulate_focalToPlain impl (next v.1) v.2)
  | .liftBind (.challenge C) next, _, prover => by
    refine (Generic.ProverStrategy.simulate_node (roles := plainRoles) impl (.challenge C) (fun
      _ => toPlain (next ⟨⟩)) _).trans ?_
    refine Eq.trans ?_ (congrArg (focalToPlain _)
      (Generic.ProverStrategy.simulate_node (roles := oracleRoles) impl
        (.challenge C) next prover)).symm
    rw [focalToPlain, focalToPlain]
    refine (congrArg (_ <$> ·) (simulateQ_map (impl := impl) prover _)).trans ?_
    refine (Functor.map_map _ _ _).trans (Eq.trans ?_ (Functor.map_map _ _ _).symm)
    refine congrArg (· <$> simulateQ impl prover) (funext fun v => ?_)
    exact funext fun c => simulate_focalToPlain impl (next ⟨⟩) (v c)
  | .liftBind (.oracle X I) next, _, prover => by
    refine (Generic.ProverStrategy.simulate_node (roles := plainRoles) impl (.message X) (fun
      _ => toPlain (next ⟨⟩)) _).trans ?_
    refine Eq.trans ?_ (congrArg (focalToPlain _)
      (Generic.ProverStrategy.simulate_node (roles := oracleRoles) impl
        (.oracle X I) next prover)).symm
    rw [focalToPlain, focalToPlain]
    refine (congrArg (_ <$> ·) (simulateQ_map (impl := impl) prover _)).trans ?_
    refine (Functor.map_map _ _ _).trans (Eq.trans ?_ (Functor.map_map _ _ _).symm)
    refine congrArg (· <$> simulateQ impl prover) (funext fun v => ?_)
    exact congrArg (Sigma.mk v.1) (simulate_focalToPlain impl (next ⟨⟩) v.2)

/-- Answering the queries of `focalOfPlain` answers the queries of the plain prover. -/
theorem simulate_focalOfPlain {ι : Type} {spec : OracleSpec ι} {n : Type → Type} [Monad n]
    [LawfulMonad n] (impl : QueryImpl spec n) : (protocol : OracleProtocolSpec) →
    {Out : Transcript protocol.toPlain → Type} →
    (prover : ProverStrategy spec protocol.toPlain Out) →
    Generic.ProverStrategy.simulate impl (focalOfPlain protocol prover) =
      focalOfPlain protocol (Generic.ProverStrategy.simulate impl prover)
  | .pure _, _, _ => rfl
  | .liftBind (.message X) next, _, prover => by
    refine (Generic.ProverStrategy.simulate_node (roles := oracleRoles) impl (.message X) next
      _).trans ?_
    refine Eq.trans ?_ (congrArg (focalOfPlain _)
      (Generic.ProverStrategy.simulate_node (roles := plainRoles) impl (.message X)
        (fun x => toPlain (next x)) prover)).symm
    refine (congrArg (_ <$> ·) (simulateQ_map (impl := impl) prover _)).trans ?_
    refine (Functor.map_map _ _ _).trans (Eq.trans ?_ (Functor.map_map _ _ _).symm)
    refine congrArg (· <$> simulateQ impl prover) (funext fun v => ?_)
    exact congrArg (Sigma.mk v.1) (simulate_focalOfPlain impl (next v.1) v.2)
  | .liftBind (.challenge C) next, _, prover => by
    refine (Generic.ProverStrategy.simulate_node (roles := oracleRoles) impl (.challenge C) next
      _).trans ?_
    refine Eq.trans ?_ (congrArg (focalOfPlain _)
      (Generic.ProverStrategy.simulate_node (roles := plainRoles) impl (.challenge C) (fun
        _ => toPlain (next ⟨⟩)) prover)).symm
    refine (congrArg (_ <$> ·) (simulateQ_map (impl := impl) prover _)).trans ?_
    refine (Functor.map_map _ _ _).trans (Eq.trans ?_ (Functor.map_map _ _ _).symm)
    refine congrArg (· <$> simulateQ impl prover) (funext fun v => ?_)
    exact funext fun c => simulate_focalOfPlain impl (next ⟨⟩) (v c)
  | .liftBind (.oracle X I) next, _, prover => by
    refine (Generic.ProverStrategy.simulate_node (roles := oracleRoles) impl (.oracle X I) next
      _).trans ?_
    refine Eq.trans ?_ (congrArg (focalOfPlain _)
      (Generic.ProverStrategy.simulate_node (roles := plainRoles) impl (.message X) (fun
        _ => toPlain (next ⟨⟩)) prover)).symm
    refine (congrArg (_ <$> ·) (simulateQ_map (impl := impl) prover _)).trans ?_
    refine (Functor.map_map _ _ _).trans (Eq.trans ?_ (Functor.map_map _ _ _).symm)
    refine congrArg (· <$> simulateQ impl prover) (funext fun v => ?_)
    exact congrArg (Sigma.mk v.1) (simulate_focalOfPlain impl (next ⟨⟩) v.2)

/-- A run of `focalToPlain prover` against the sampler of `protocol.toPlain` with the draws
`plainDraw protocol draw` gives the transcripts and outputs of a run of `prover` against the
sampler of `protocol` with the draws `draw`. It is stated with a continuation `g` that reads the
full transcript. -/
theorem run_focalToPlain {m : Type → Type} [Monad m] [LawfulMonad m] :
    (protocol : OracleProtocolSpec) → {Out : OracleTranscript protocol → Type} →
    (prover : Focal oracleRoles m protocol Out) →
    (draw : (c : ChallengeNode oracleRoles protocol) →
      m (challengeSpec oracleRoles protocol c)) →
    {β : Type} → (g : ((tr : OracleTranscript protocol) × Out tr × Unit) → m β) →
    (Interaction.TwoParty.Lens.run protocol.toPlain (focalToPlain protocol prover)
        (sampler plainRoles protocol.toPlain (plainDraw protocol draw)) >>= fun r =>
          g ⟨ofPlainTranscript protocol r.1, r.2.1, r.2.2⟩) =
      (Interaction.TwoParty.Lens.run protocol prover (sampler oracleRoles protocol draw) >>= g)
  | .pure ⟨⟩, Out, prover, _, _, g => by
    refine (congrArg (· >>= _) (run_pure (l := plainRoles) (m := m)
      (OutP := fun tr => Out (ofPlainTranscript (.pure ⟨⟩) tr)) (OutC := fun _ => Unit)
      prover (pure ⟨⟩))).trans (Eq.trans ?_ (congrArg (· >>= g) (run_pure (l := oracleRoles)
        (m := m) (OutP := Out) (OutC := fun _ => Unit) prover (pure ⟨⟩))).symm)
    refine (bind_assoc _ _ _).trans (Eq.trans ?_ (bind_assoc _ _ _).symm)
    refine bind_congr fun _ => ?_
    simp only [LawfulMonad.pure_bind]
    exact LawfulMonad.pure_bind _ _
  | .liftBind (.message X) next, _, prover, draw, _, g => by
    refine (run_sampler_sender (roles := plainRoles) (a := (.message X)) (next := (fun x => toPlain
      (next x))) rfl (focalToPlain _ prover) (plainDraw _ draw)
      _).trans ?_
    refine Eq.trans ?_ (run_sampler_sender (roles := oracleRoles) (a := (.message X))
      (next := next) rfl prover draw
      g).symm
    erw [cast_eq, cast_eq]
    rw [focalToPlain]
    refine (bind_map_left _ _ _).trans ?_
    exact bind_congr fun v => run_focalToPlain (next v.1) v.2
      (fun c => draw ⟨.inr ⟨v.1, c.val⟩, c.property⟩)
      (fun r => g ⟨⟨v.1, r.1⟩, r.2.1, r.2.2⟩)
  | .liftBind (.challenge C) next, _, prover, draw, _, g => by
    refine (run_sampler_receiver (roles := plainRoles) (a := (.challenge C)) (next := (fun
      _ => toPlain (next ⟨⟩))) rfl (focalToPlain _ prover) (plainDraw _ draw)
      _).trans ?_
    refine Eq.trans ?_ (run_sampler_receiver (roles := oracleRoles) (a := (.challenge C))
      (next := next) rfl prover draw
      g).symm
    erw [cast_eq, cast_eq]
    rw [focalToPlain]
    refine (bind_map_left _ _ _).trans ?_
    exact bind_congr fun f => bind_congr fun c => run_focalToPlain (next ⟨⟩) (f c)
      (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)
      (fun r => g ⟨⟨c, r.1⟩, r.2.1, r.2.2⟩)
  | .liftBind (.oracle X I) next, _, prover, draw, _, g => by
    refine (run_sampler_sender (roles := plainRoles) (a := (.message X)) (next := (fun _ => toPlain
      (next ⟨⟩))) rfl (focalToPlain _ prover) (plainDraw _ draw)
      _).trans ?_
    refine Eq.trans ?_ (run_sampler_sender (roles := oracleRoles) (a := (.oracle X I))
      (next := next) rfl prover draw
      g).symm
    erw [cast_eq, cast_eq]
    rw [focalToPlain]
    refine (bind_map_left _ _ _).trans ?_
    exact bind_congr fun v => run_focalToPlain (next ⟨⟩) v.2
      (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)
      (fun r => g ⟨⟨v.1, r.1⟩, r.2.1, r.2.2⟩)

/-- A run of `focalOfPlain prover` against the sampler of `protocol` with the draws `draw` gives
the transcripts and outputs of a run of `prover` against the sampler of `protocol.toPlain` with
the draws `plainDraw protocol draw`. It is stated with a continuation `g` that reads the plain
transcript. -/
theorem run_focalOfPlain {m : Type → Type} [Monad m] [LawfulMonad m] :
    (protocol : OracleProtocolSpec) → {Out : Transcript protocol.toPlain → Type} →
    (prover : Focal plainRoles m protocol.toPlain Out) →
    (draw : (c : ChallengeNode oracleRoles protocol) →
      m (challengeSpec oracleRoles protocol c)) →
    {β : Type} → (g : ((tr : Transcript protocol.toPlain) × Out tr × Unit) → m β) →
    (Interaction.TwoParty.Lens.run protocol (focalOfPlain protocol prover)
        (sampler oracleRoles protocol draw) >>= fun r =>
          g ⟨toPlainTranscript protocol r.1, r.2.1, r.2.2⟩) =
      (Interaction.TwoParty.Lens.run protocol.toPlain prover
        (sampler plainRoles protocol.toPlain (plainDraw protocol draw)) >>= g)
  | .pure ⟨⟩, Out, prover, _, _, g => by
    refine (congrArg (· >>= _) (run_pure (l := oracleRoles) (m := m)
      (OutP := fun tr => Out (toPlainTranscript (.pure ⟨⟩) tr)) (OutC := fun _ => Unit)
      prover (pure ⟨⟩))).trans (Eq.trans ?_ (congrArg (· >>= g) (run_pure (l := plainRoles)
        (m := m) (OutP := Out) (OutC := fun _ => Unit) prover (pure ⟨⟩))).symm)
    refine (bind_assoc _ _ _).trans (Eq.trans ?_ (bind_assoc _ _ _).symm)
    refine bind_congr fun _ => ?_
    simp only [LawfulMonad.pure_bind]
    exact (LawfulMonad.pure_bind _ _).symm
  | .liftBind (.message X) next, _, prover, draw, _, g => by
    refine (run_sampler_sender (roles := oracleRoles) (a := (.message X)) (next := next) rfl
      (focalOfPlain _ prover) draw
      _).trans ?_
    refine Eq.trans ?_ (run_sampler_sender (roles := plainRoles) (a := (.message X)) (next :=
      (fun x => toPlain (next x))) rfl prover (plainDraw _ draw)
      g).symm
    erw [cast_eq, cast_eq]
    refine (bind_map_left _ _ _).trans ?_
    exact bind_congr fun v => run_focalOfPlain (next v.1) v.2
      (fun c => draw ⟨.inr ⟨v.1, c.val⟩, c.property⟩)
      (fun r => g ⟨⟨v.1, r.1⟩, r.2.1, r.2.2⟩)
  | .liftBind (.challenge C) next, _, prover, draw, _, g => by
    refine (run_sampler_receiver (roles := oracleRoles) (a := (.challenge C)) (next := next) rfl
      (focalOfPlain _ prover) draw
      _).trans ?_
    refine Eq.trans ?_ (run_sampler_receiver (roles := plainRoles) (a := (.challenge C)) (next :=
      (fun _ => toPlain (next ⟨⟩))) rfl prover (plainDraw _ draw)
      g).symm
    erw [cast_eq, cast_eq]
    refine (bind_map_left _ _ _).trans ?_
    exact bind_congr fun f => bind_congr fun c => run_focalOfPlain (next ⟨⟩) (f c)
      (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)
      (fun r => g ⟨⟨c, r.1⟩, r.2.1, r.2.2⟩)
  | .liftBind (.oracle X I) next, _, prover, draw, _, g => by
    refine (run_sampler_sender (roles := oracleRoles) (a := (.oracle X I)) (next := next) rfl
      (focalOfPlain _ prover) draw
      _).trans ?_
    refine Eq.trans ?_ (run_sampler_sender (roles := plainRoles) (a := (.message X)) (next := (fun
      _ => toPlain (next ⟨⟩))) rfl prover (plainDraw _ draw)
      g).symm
    erw [cast_eq, cast_eq]
    refine (bind_map_left _ _ _).trans ?_
    exact bind_congr fun v => run_focalOfPlain (next ⟨⟩) v.2
      (fun c => draw ⟨.inr ⟨⟨⟩, c.val⟩, c.property⟩)
      (fun r => g ⟨⟨v.1, r.1⟩, r.2.1, r.2.2⟩)

end OracleProtocolSpec

open OracleProtocolSpec

/-! ### Answering the queries of a plain run -/

namespace OracleProtocolSpec

section Route

/-- `plainDraw` commutes with any map applied to every draw. -/
theorem plainDraw_map {m : Type → Type v} {n : Type → Type v'} (F : {α : Type} → m α → n α) :
    (protocol : OracleProtocolSpec) →
    (draw : (c : ChallengeNode oracleRoles protocol) → m (challengeSpec oracleRoles protocol c)) →
    (c : ChallengeNode plainRoles protocol.toPlain) →
    plainDraw protocol (fun c => F (draw c)) c = F (plainDraw protocol draw c)
  | .pure _, _, c => c.val.elim
  | .liftBind (.message _) _, _, ⟨.inl _, h⟩ => nomatch h
  | .liftBind (.message _) next, draw, ⟨.inr ⟨x, node⟩, h⟩ =>
    @plainDraw_map m n F (next x) (fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩) ⟨node, h⟩
  | .liftBind (.challenge _) _, _, ⟨.inl _, _⟩ => rfl
  | .liftBind (.challenge _) next, draw, ⟨.inr ⟨_, node⟩, h⟩ =>
    @plainDraw_map m n F (next PUnit.unit)
      (fun c => draw ⟨.inr ⟨PUnit.unit, c.val⟩, c.property⟩) ⟨node, h⟩
  | .liftBind (.oracle _ _) _, _, ⟨.inl _, h⟩ => nomatch h
  | .liftBind (.oracle _ _) next, draw, ⟨.inr ⟨_, node⟩, h⟩ =>
    @plainDraw_map m n F (next PUnit.unit)
      (fun c => draw ⟨.inr ⟨PUnit.unit, c.val⟩, c.property⟩) ⟨node, h⟩

/-- The routing of a plain run, applied to the private coins and the challenges of a classical
run: a coin query stays a coin query, and the challenge query at a plain node becomes the
challenge query at its erased node. -/
theorem routeWithCoins_routeChallenges_draw (protocol : OracleProtocolSpec) :
    (fun c => simulateQ (routeChallenges protocol).routeWithCoins
        (QueryImpl.challengeWithCoins (ambient := []ₒ)
          (chal := challengeSpec plainRoles protocol.toPlain) c)) =
      plainDraw protocol
        (fun c => liftM ((unifSpec + challengeSpec oracleRoles protocol).query (.inr c))) := by
  funext c
  change simulateQ _ (liftM ((unifSpec + ([]ₒ + challengeSpec plainRoles
      protocol.toPlain)).query (.inr (.inr c)))) = _
  rw [simulateQ_spec_query]
  change liftComp (plainDraw protocol _ c) _ = _
  refine (plainDraw_map
    (fun {β} (x : OracleComp (challengeSpec oracleRoles protocol) β) =>
      liftComp x (unifSpec + challengeSpec oracleRoles protocol)) protocol _ c).symm.trans ?_
  congr 1

/-- The routing of a plain run sends the prover's coin queries to the coin queries of the oracle
run. The empty spec has no query. -/
theorem routeWithCoins_routeChallenges_prover (protocol : OracleProtocolSpec) :
    (⟨fun q => simulateQ (routeChallenges protocol).routeWithCoins
        (QueryImpl.proverWithCoins (ambient := []ₒ)
          (chal := challengeSpec plainRoles protocol.toPlain) q)⟩ :
      QueryImpl (unifSpec + []ₒ) (OracleComp (unifSpec + challengeSpec oracleRoles protocol))) =
      QueryImpl.ofLift unifSpec (OracleComp (unifSpec + challengeSpec oracleRoles protocol)) +
        QueryImpl.empty (m := OracleComp (unifSpec + challengeSpec oracleRoles protocol)) := by
  ext q
  rcases q with q | q
  · change simulateQ _ (liftM ((unifSpec + ([]ₒ + challengeSpec plainRoles
      protocol.toPlain)).query (.inl q))) = _
    rw [simulateQ_spec_query]
    rfl
  · exact q.elim

end Route

/-! ### Classical provers

A classical prover of an oracle protocol draws private coins from `unifSpec`. The classical
prover of the plain protocol `protocol.toPlain` also has the plain verifier's oracles, which are
the empty spec `[]ₒ`. The two translations below add and remove that empty spec. -/

/-- Answer the queries of a prover over `unifSpec + []ₒ` with its coins alone. -/
def coinsOfPlain : QueryImpl (unifSpec + ([]ₒ : OracleSpec PEmpty.{1})) (OracleComp unifSpec) :=
  QueryImpl.id' unifSpec + QueryImpl.empty (m := OracleComp unifSpec)

/-- A classical prover of `protocol` as a classical prover of `protocol.toPlain`: the same moves
with the same coins. -/
def classicalProverToPlain (protocol : OracleProtocolSpec)
    {ProverOut : OracleTranscript protocol → Type}
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    ProverStrategy (unifSpec + []ₒ) protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)) :=
  protocol.focalToPlain (prover.simulate (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + []ₒ))))

/-- A classical prover of `protocol.toPlain` as a classical prover of `protocol`: the same moves
with the same coins. -/
def classicalProverOfPlain (protocol : OracleProtocolSpec)
    {ProverOut : Transcript protocol.toPlain → Type}
    (prover : ProverStrategy (unifSpec + []ₒ) protocol.toPlain ProverOut) :
    OracleProverStrategy unifSpec protocol (fun tr => ProverOut (protocol.toPlainTranscript tr)) :=
  protocol.focalOfPlain (prover.simulate coinsOfPlain)

/-- Lifting the coin queries of a prover into `unifSpec + []ₒ` and then answering them by its coins
alone gives the prover back. -/
theorem simulate_coinsOfPlain_simulate_ofLift {protocol : OracleProtocolSpec}
    {ProverOut : OracleTranscript protocol → Type}
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    Generic.ProverStrategy.simulate coinsOfPlain
        (Generic.ProverStrategy.simulate
          (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + []ₒ))) prover) = prover := by
  rw [Generic.ProverStrategy.simulate_simulate]
  have handler : (⟨fun q => simulateQ coinsOfPlain
      (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + []ₒ)) q)⟩ :
        QueryImpl unifSpec (OracleComp unifSpec)) = QueryImpl.id' unifSpec := by
    ext q : 1
    change simulateQ coinsOfPlain (liftM (unifSpec.query q)) = _
    rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query, simulateQ_spec_query]
    rfl
  rw [handler, Generic.ProverStrategy.simulate_id']

/-- The oracle outcome with the transcript, prover output and verdict of a plain outcome. -/
def ofPlainOutcome (protocol : OracleProtocolSpec) {ProverOut : OracleTranscript protocol → Type}
    {S : Type}
    (obs : Outcome plainRoles protocol.toPlain
      (fun tr => ProverOut (protocol.ofPlainTranscript tr)) S) :
    Outcome oracleRoles protocol ProverOut S :=
  ⟨protocol.ofPlainTranscript obs.1, obs.2.1, obs.2.2⟩

end OracleProtocolSpec

/-! ### The plain verifier of an oracle verifier -/

namespace OracleVerifier

variable {protocol : OracleProtocolSpec}
  {StmtIn StmtOut : Type} {inputOracles outputOracles : OracleBundle}

/-- The decision of `V` on the full transcript `tr`, for the input statement `stmt.1` with input
oracle data `stmt.2`. Its queries to the input oracles and the oracle messages are answered from
`stmt.2` and the message values in `tr`. An accepted decision returns the output statement with
the data of its output oracles. -/
def decisionOn (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol) :
    Option (Output StmtOut outputOracles) :=
  (V.verifyWith stmt.1 (toView protocol tr) (stmt.2, viewMessages protocol tr)).map fun t =>
    (t, (V.outputMap stmt.1 (toView protocol tr)).f (stmt.2, viewMessages protocol tr))

/-- The plain verifier of `protocol.toPlain` that makes the decision of `V`. Its input is a
statement with the data of the input oracles, and it reads the full transcript, oracle message
values included. Its queries to the input oracles and the oracle messages are answered from the
input data and the transcript, so it queries no oracle: it lives over the empty spec `[]ₒ`. An
accepted decision outputs the output statement with the data of the output oracles. -/
def toPlain (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) :
    Verifier []ₒ protocol.toPlain (StmtIn × inputOracles.Data)
      (Output StmtOut outputOracles) where
  verify stmt tr := OptionT.mk (pure (V.decisionOn stmt (protocol.ofPlainTranscript tr)))

@[simp] theorem toPlain_verify
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn × inputOracles.Data) (tr : Transcript protocol.toPlain) :
    (V.toPlain.verify stmt tr).run = pure (V.decisionOn stmt (protocol.ofPlainTranscript tr)) :=
  rfl

/-- The classical run of `V.toPlain` against `classicalProverToPlain prover`, with its challenge
queries routed to the challenge queries of the oracle run, is the run of `V` against `prover`. -/
theorem map_simulateQ_runWithCoins_toPlain
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) {ProverOut : OracleTranscript protocol → Type}
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    protocol.ofPlainOutcome <$> simulateQ (routeChallenges protocol).routeWithCoins
        (V.toPlain.runWithCoins (stmt, data) (protocol.classicalProverToPlain prover)) =
      V.run stmt data prover := by
  rw [OracleVerifier.run_eq, Verifier.runWithCoins, Verifier.liftWorld_self, simulateQ_bind,
    simulateQ_run_simulate_sampler, OracleProtocolSpec.routeWithCoins_routeChallenges_prover,
    OracleProtocolSpec.routeWithCoins_routeChallenges_draw,
      OracleProtocolSpec.classicalProverToPlain,
    OracleProtocolSpec.simulate_focalToPlain,
    Generic.ProverStrategy.simulate_simulate, _root_.map_bind]
  have handler : (⟨fun q => simulateQ
      (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + challengeSpec oracleRoles protocol)) +
        QueryImpl.empty (m := OracleComp (unifSpec + challengeSpec oracleRoles protocol)))
      (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + []ₒ)) q)⟩ :
        QueryImpl unifSpec (OracleComp (unifSpec + challengeSpec oracleRoles protocol))) =
      ⟨fun q => liftM ((unifSpec + challengeSpec oracleRoles protocol).query (.inl q))⟩ := by
    ext q
    exact simulateQ_spec_query _ (Sum.inl q)
  rw [handler]
  refine Eq.trans ?_ (OracleProtocolSpec.run_focalToPlain protocol _ _ _)
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, ⟨⟩⟩ := r
  simp only [simulateQ_bind, simulateQ_pure, toPlain_verify, _root_.map_bind]
  rfl

/-- The run of `V` against `classicalProverOfPlain prover`, with each transcript sent to the plain
transcript with the same moves, is the classical run of `V.toPlain` against `prover` with its
challenge queries routed to the challenge queries of the oracle run. -/
theorem map_run_classicalProverOfPlain
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) {ProverOut : Transcript protocol.toPlain → Type}
    (prover : ProverStrategy (unifSpec + []ₒ) protocol.toPlain ProverOut) :
    (fun outcome => ⟨protocol.toPlainTranscript outcome.1, outcome.2.1, outcome.2.2⟩) <$>
        V.run stmt data (protocol.classicalProverOfPlain prover) =
      simulateQ (routeChallenges protocol).routeWithCoins
        (V.toPlain.runWithCoins (stmt, data) prover) := by
  rw [OracleVerifier.run_eq, Verifier.runWithCoins, Verifier.liftWorld_self, simulateQ_bind,
    simulateQ_run_simulate_sampler, OracleProtocolSpec.routeWithCoins_routeChallenges_prover,
    OracleProtocolSpec.routeWithCoins_routeChallenges_draw,
      OracleProtocolSpec.classicalProverOfPlain,
    OracleProtocolSpec.simulate_focalOfPlain,
    Generic.ProverStrategy.simulate_simulate, _root_.map_bind]
  have handler : (⟨fun q => simulateQ
      (⟨fun q => liftM ((unifSpec + challengeSpec oracleRoles protocol).query (.inl q))⟩ :
        QueryImpl unifSpec (OracleComp (unifSpec + challengeSpec oracleRoles protocol)))
      (OracleProtocolSpec.coinsOfPlain q)⟩ :
        QueryImpl (unifSpec + []ₒ) (OracleComp (unifSpec + challengeSpec oracleRoles protocol))) =
      QueryImpl.ofLift unifSpec (OracleComp (unifSpec + challengeSpec oracleRoles protocol)) +
        QueryImpl.empty (m := OracleComp (unifSpec + challengeSpec oracleRoles protocol)) := by
    ext q
    rcases q with q | q
    · exact simulateQ_spec_query _ q
    · exact q.elim
  rw [handler]
  refine Eq.trans ?_ (OracleProtocolSpec.run_focalOfPlain protocol _ _ _)
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, ⟨⟩⟩ := r
  simp only [simulateQ_bind, simulateQ_pure, toPlain_verify,
    OracleProtocolSpec.ofPlainTranscript_toPlainTranscript]
  rfl

end OracleVerifier

end Interactive
