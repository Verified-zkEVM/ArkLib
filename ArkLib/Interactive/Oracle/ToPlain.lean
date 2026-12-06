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
into a plain verifier of that protocol. Classical soundness, valid acceptance, classical
knowledge soundness and the round-by-round notions of an oracle verifier are defined as the plain
notions of its translation. The forms of soundness and valid acceptance under an arbitrary
interpretation or handler are defined over the oracle run, and lemmas relate them to the
translation (`Security/Soundness.lean`). `Security/ExtractorToPlain.lean` relates the extraction
games of the two verifiers.

* `OracleProtocol.toPlain` turns each oracle message `oracle X I rest` into the public message
  `message X fun _ => rest`. Its value does not select the rest of the protocol, as before.
* `OracleProtocol.transcriptEquiv` identifies the full transcripts of `protocol` with the
  transcripts of `protocol.toPlain`.
* `OracleProtocol.focalToPlain` and `OracleProtocol.focalOfPlain` translate prover strategies in
  both directions. `run_focalToPlain` and `run_focalOfPlain` show that a run against the sampler
  gives the same transcripts.
* `ChallengeNode.erase` sends a challenge node of `protocol.toPlain` to the challenge node of
  `protocol` it comes from. It forgets the values of earlier oracle messages, so it is not
  injective: an oracle message of type `Bool` followed by a challenge has one oracle challenge
  node and two plain ones. `OracleProtocol.plainDraw` draws the challenge at a plain node with the
  oracle draw at its erased node.
* `OracleVerifier.toPlain` is the plain verifier of `protocol.toPlain` that decides like the oracle
  verifier on the input statement paired with the input oracle data. It answers the queries to the
  input oracles and to the oracle messages from that data and from the transcript.
* `OracleVerifier.map_simulateQ_run_toPlain_focalToPlain` and
  `OracleVerifier.map_run_focalOfPlain` show that the run of `V.toPlain` is the run of `V`, once
  `OracleProtocol.routeChallenges` sends each challenge query of the plain run to the oracle
  challenge query at its erased node. `OracleProtocol.plainHandler` answers the queries of a plain
  run the way a handler of the oracle run answers them (`simulateQ_routeChallenges`).

## Main definitions

* `OracleProtocol.toPlain`, `OracleProtocol.toPlainTranscript`,
  `OracleProtocol.ofPlainTranscript`, `OracleProtocol.transcriptEquiv`.
* `OracleProtocol.eraseNode`, `ChallengeNode.erase`, `OracleProtocol.plainDraw`,
  `OracleProtocol.plainDrawImpl`, `OracleProtocol.routeChallenges`, `OracleProtocol.plainHandler`.
* `OracleProtocol.focalToPlain`, `OracleProtocol.focalOfPlain`.
* `OracleVerifier.decisionOn`, `OracleVerifier.toPlain`.
-/

@[expose] public section

universe v v'

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

namespace OracleProtocol

/-! ### The plain protocol -/

/-- The plain protocol of an oracle protocol: each oracle message of type `X` becomes a public
message of type `X` whose value does not select the rest of the protocol. Public messages and
challenges stay as they are. -/
def toPlain : OracleProtocol → Protocol
  | .pure u => .pure u
  | .liftBind (.message X) next => .liftBind (.message X) fun x => toPlain (next x)
  | .liftBind (.challenge C) next => .liftBind (.challenge C) fun _ => toPlain (next ⟨⟩)
  | .liftBind (.oracle X _) next => .liftBind (.message X) fun _ => toPlain (next ⟨⟩)

@[simp]
theorem toPlain_done : done.toPlain = Protocol.done := rfl

@[simp]
theorem toPlain_message (X : Type) (rest : X → OracleProtocol) :
    (message X rest).toPlain = Protocol.message X fun x => (rest x).toPlain := rfl

@[simp]
theorem toPlain_oracle (X : Type) (I : OracleInterface X) (rest : OracleProtocol) :
    (oracle X I rest).toPlain = Protocol.message X fun _ => rest.toPlain := rfl

@[simp]
theorem toPlain_challenge (C : Type) (rest : OracleProtocol) :
    (challenge C rest).toPlain = Protocol.challenge C rest.toPlain := rfl

/-! ### Transcripts -/

/-- A full transcript of `protocol` as a transcript of `protocol.toPlain`. Each move keeps its
value. -/
def toPlainTranscript : (protocol : OracleProtocol) → OracleTranscript protocol →
    Transcript protocol.toPlain
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, ⟨x, tr⟩ => ⟨x, toPlainTranscript (next x) tr⟩
  | .liftBind (.challenge _) next, ⟨c, tr⟩ => ⟨c, toPlainTranscript (next ⟨⟩) tr⟩
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ => ⟨x, toPlainTranscript (next ⟨⟩) tr⟩

/-- A transcript of `protocol.toPlain` as a full transcript of `protocol`. Each move keeps its
value. -/
def ofPlainTranscript : (protocol : OracleProtocol) → Transcript protocol.toPlain →
    OracleTranscript protocol
  | .pure _, _ => ⟨⟩
  | .liftBind (.message _) next, ⟨x, tr⟩ => ⟨x, ofPlainTranscript (next x) tr⟩
  | .liftBind (.challenge _) next, ⟨c, tr⟩ => ⟨c, ofPlainTranscript (next ⟨⟩) tr⟩
  | .liftBind (.oracle _ _) next, ⟨x, tr⟩ => ⟨x, ofPlainTranscript (next ⟨⟩) tr⟩

@[simp]
theorem ofPlainTranscript_toPlainTranscript : (protocol : OracleProtocol) →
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
theorem toPlainTranscript_ofPlainTranscript : (protocol : OracleProtocol) →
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
def transcriptEquiv (protocol : OracleProtocol) :
    OracleTranscript protocol ≃ Transcript protocol.toPlain where
  toFun := toPlainTranscript protocol
  invFun := ofPlainTranscript protocol
  left_inv := ofPlainTranscript_toPlainTranscript protocol
  right_inv := toPlainTranscript_ofPlainTranscript protocol

/-! ### Challenge nodes -/

/-- The node of `protocol` that a node of `protocol.toPlain` comes from. A node of the plain
protocol below a former oracle message records the message's value, and the oracle node records
only the marker, so this map forgets that value. -/
def eraseNode : (protocol : OracleProtocol) → Node protocol.toPlain → Node protocol
  | .pure _, n => n.elim
  | .liftBind (.message _) _, .inl u => .inl u
  | .liftBind (.message _) next, .inr ⟨x, n⟩ => .inr ⟨x, eraseNode (next x) n⟩
  | .liftBind (.challenge _) _, .inl u => .inl u
  | .liftBind (.challenge _) next, .inr ⟨_, n⟩ => .inr ⟨⟨⟩, eraseNode (next ⟨⟩) n⟩
  | .liftBind (.oracle _ _) _, .inl u => .inl u
  | .liftBind (.oracle _ _) next, .inr ⟨_, n⟩ => .inr ⟨⟨⟩, eraseNode (next ⟨⟩) n⟩

/-- A node and its erased node have the same owner. -/
theorem owner_position_eraseNode : (protocol : OracleProtocol) → (n : Node protocol.toPlain) →
    owner oracleRoles ((eraseNode protocol n).position protocol) =
      owner plainRoles (n.position protocol.toPlain)
  | .pure _, n => n.elim
  | .liftBind (.message _) _, .inl _ => rfl
  | .liftBind (.message _) next, .inr ⟨x, n⟩ => owner_position_eraseNode (next x) n
  | .liftBind (.challenge _) _, .inl _ => rfl
  | .liftBind (.challenge _) next, .inr ⟨_, n⟩ => owner_position_eraseNode (next ⟨⟩) n
  | .liftBind (.oracle _ _) _, .inl _ => rfl
  | .liftBind (.oracle _ _) next, .inr ⟨_, n⟩ => owner_position_eraseNode (next ⟨⟩) n

end OracleProtocol

/-- The challenge node of the oracle protocol `protocol` that a challenge node of
`protocol.toPlain` comes from. It forgets the values of the oracle messages before the node. -/
def ChallengeNode.erase {protocol : OracleProtocol}
    (c : ChallengeNode plainRoles protocol.toPlain) : ChallengeNode oracleRoles protocol :=
  ⟨OracleProtocol.eraseNode protocol c.1,
    (OracleProtocol.owner_position_eraseNode protocol c.1).trans c.2⟩

namespace OracleProtocol

/-- The challenge draws of `protocol.toPlain` given by the draws `draw` of `protocol`: the draw at
a plain challenge node is the draw at its erased node (`ChallengeNode.erase`). -/
def plainDraw {m : Type → Type v} : (protocol : OracleProtocol) →
    ((c : ChallengeNode oracleRoles protocol) → m (challengeSpec oracleRoles protocol c)) →
    (c : ChallengeNode plainRoles protocol.toPlain) →
      m (challengeSpec plainRoles protocol.toPlain c)
  | .pure _, _, c => c.1.elim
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
def plainDrawImpl {m : Type → Type v} (protocol : OracleProtocol)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) m) :
    QueryImpl (challengeSpec plainRoles protocol.toPlain) m :=
  ⟨plainDraw protocol fun c => draw c⟩

/-- Answer the queries of a run of `protocol.toPlain` with the oracles of a run of `protocol`.
Ambient queries pass through, and the challenge query at a plain node becomes the challenge query
at its erased node. -/
def routeChallenges {ι : Type} (ambient : OracleSpec ι) (protocol : OracleProtocol) :
    QueryImpl (ambient + challengeSpec plainRoles protocol.toPlain)
      (OracleComp (ambient + challengeSpec oracleRoles protocol)) :=
  ⟨fun
    | .inl q => liftM ((ambient + challengeSpec oracleRoles protocol).query (.inl q))
    | .inr c => plainDraw protocol
        (fun c => liftM ((ambient + challengeSpec oracleRoles protocol).query (.inr c))) c⟩

/-- A handler for the oracles of a run of `protocol` as a handler for a run of
`protocol.toPlain`: ambient queries go to `handler`, and the challenge query at a plain node is
the challenge query at its erased node. -/
def plainHandler {ι : Type} {ambient : OracleSpec ι} {m : Type → Type v}
    (protocol : OracleProtocol)
    (handler : QueryImpl (ambient + challengeSpec oracleRoles protocol) m) :
    QueryImpl (ambient + challengeSpec plainRoles protocol.toPlain) m :=
  ⟨fun
    | .inl q => handler (.inl q)
    | .inr c => plainDraw protocol (fun c => handler (.inr c)) c⟩

/-! ### Prover strategies -/

/-- A prover strategy of `protocol` as a prover strategy of `protocol.toPlain`. It makes the same
moves, and its output after a plain transcript is its output after the full transcript with the
same moves. -/
def focalToPlain {m : Type → Type} [Functor m] : (protocol : OracleProtocol) →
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
def focalOfPlain {m : Type → Type} [Functor m] : (protocol : OracleProtocol) →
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
theorem simulate_focalToPlain {ι : Type} {ambient : OracleSpec ι} {n : Type → Type} [Monad n]
    [LawfulMonad n] (impl : QueryImpl ambient n) : (protocol : OracleProtocol) →
    {Out : OracleTranscript protocol → Type} →
    (prover : OracleProverStrategy ambient protocol Out) →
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
theorem simulate_focalOfPlain {ι : Type} {ambient : OracleSpec ι} {n : Type → Type} [Monad n]
    [LawfulMonad n] (impl : QueryImpl ambient n) : (protocol : OracleProtocol) →
    {Out : Transcript protocol.toPlain → Type} →
    (prover : ProverStrategy ambient protocol.toPlain Out) →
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
    (protocol : OracleProtocol) → {Out : OracleTranscript protocol → Type} →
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
    (protocol : OracleProtocol) → {Out : Transcript protocol.toPlain → Type} →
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

end OracleProtocol

open OracleProtocol

/-! ### Answering the queries of a plain run -/

namespace OracleProtocol

section Route

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι}

/-- `plainDraw` commutes with any map applied to every draw. -/
theorem plainDraw_map {m : Type → Type v} {n : Type → Type v'} (F : {α : Type} → m α → n α) :
    (protocol : OracleProtocol) →
    (draw : (c : ChallengeNode oracleRoles protocol) → m (challengeSpec oracleRoles protocol c)) →
    (c : ChallengeNode plainRoles protocol.toPlain) →
    plainDraw protocol (fun c => F (draw c)) c = F (plainDraw protocol draw c)
  | .pure _, _, c => c.1.elim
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

/-- Routing the queries of a plain run and then answering them with `handler` answers them with
`plainHandler protocol handler`. -/
theorem simulateQ_routeChallenges {m : Type → Type v} [Monad m] [LawfulMonad m]
    (protocol : OracleProtocol)
    (handler : QueryImpl (ambient + challengeSpec oracleRoles protocol) m) {α : Type}
    (program : OracleComp (ambient + challengeSpec plainRoles protocol.toPlain) α) :
    simulateQ handler (simulateQ (routeChallenges ambient protocol) program) =
      simulateQ (plainHandler protocol handler) program := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  ext q
  rcases q with q | c
  · exact simulateQ_spec_query _ _
  · refine (plainDraw_map
      (fun {β} (program : OracleComp (ambient + challengeSpec oracleRoles protocol) β) =>
        simulateQ handler program) protocol
      (fun c => liftM ((ambient + challengeSpec oracleRoles protocol).query (.inr c)))
      c).symm.trans ?_
    exact congrArg (fun draw => plainDraw protocol draw c)
      (funext fun c => simulateQ_spec_query handler (Sum.inr c))

/-- Routing the queries of a lifted ambient program sends each ambient query to the same ambient
query. -/
theorem simulateQ_routeChallenges_liftComp (protocol : OracleProtocol) {α : Type}
    (program : OracleComp ambient α) :
    simulateQ (routeChallenges ambient protocol)
        (liftComp program (ambient + challengeSpec plainRoles protocol.toPlain)) =
      simulateQ (⟨fun q => liftM ((ambient + challengeSpec oracleRoles protocol).query (.inl q))⟩ :
        QueryImpl ambient (OracleComp (ambient + challengeSpec oracleRoles protocol))) program := by
  rw [liftComp_def, ← QueryImpl.simulateQ_compose]
  congr 1

/-- Routing the ambient queries that a plain run sends to the prover. -/
theorem routeChallenges_ofLift (protocol : OracleProtocol) :
    (⟨fun q => simulateQ (routeChallenges ambient protocol)
        (QueryImpl.ofLift ambient
          (OracleComp (ambient + challengeSpec plainRoles protocol.toPlain)) q)⟩ :
      QueryImpl ambient (OracleComp (ambient + challengeSpec oracleRoles protocol))) =
      ⟨fun q => liftM ((ambient + challengeSpec oracleRoles protocol).query (.inl q))⟩ := by
  ext q
  exact simulateQ_spec_query (routeChallenges ambient protocol) (Sum.inl q)

/-- Routing the challenge draws of a plain run. -/
theorem routeChallenges_draw (protocol : OracleProtocol) :
    (fun c => simulateQ (routeChallenges ambient protocol)
        (QueryImpl.ofLift (challengeSpec plainRoles protocol.toPlain)
          (OracleComp (ambient + challengeSpec plainRoles protocol.toPlain)) c)) =
      plainDraw protocol
        (fun c => liftM ((ambient + challengeSpec oracleRoles protocol).query (.inr c))) := by
  funext c
  exact simulateQ_spec_query (routeChallenges ambient protocol) (Sum.inr c)

end Route

end OracleProtocol

/-! ### The plain verifier of an oracle verifier -/

namespace OracleVerifier

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {protocol : OracleProtocol}
  {StmtIn StmtOut : Type} {inputOracles outputOracles : OracleBundle}

/-- The decision of `V` on the full transcript `tr`, for the input statement `stmt.1` with input
oracle data `stmt.2`. Its queries to the input oracles and the oracle messages are answered from
`stmt.2` and the message values in `tr`. An accepted decision returns the output statement with
the data of its output oracles. -/
def decisionOn (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn × inputOracles.Data) (tr : OracleTranscript protocol) :
    OracleComp ambient (Option (Output StmtOut outputOracles)) :=
  (fun verdict => verdict.map fun t =>
    (t, (V.outputMap stmt.1 (toView protocol tr)).f (stmt.2, viewMessages protocol tr))) <$>
    V.verifyWith stmt.1 (toView protocol tr) (stmt.2, viewMessages protocol tr)

/-- The plain verifier of `protocol.toPlain` that makes the decision of `V`. Its input is a
statement with the data of the input oracles, and it reads the full transcript, oracle message
values included. Its queries to the input oracles and the oracle messages are answered from the
input data and the transcript, and an accepted decision outputs the output statement with the data
of the output oracles. -/
def toPlain (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles) :
    Verifier ambient protocol.toPlain (StmtIn × inputOracles.Data)
      (Output StmtOut outputOracles) where
  verify stmt tr := OptionT.mk (V.decisionOn stmt (protocol.ofPlainTranscript tr))

@[simp] theorem toPlain_verify
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn × inputOracles.Data) (tr : Transcript protocol.toPlain) :
    (V.toPlain.verify stmt tr).run = V.decisionOn stmt (protocol.ofPlainTranscript tr) := rfl

/-- The plain run of `V.toPlain` against `focalToPlain prover`, with its queries routed to the
queries of the oracle run, is the oracle run of `V` against `prover`. -/
theorem map_simulateQ_run_toPlain_focalToPlain
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) {ProverOut : OracleTranscript protocol → Type}
    (prover : OracleProverStrategy ambient protocol ProverOut) :
    (fun outcome => ⟨protocol.ofPlainTranscript outcome.1, outcome.2.1, outcome.2.2⟩) <$>
        simulateQ (routeChallenges ambient protocol)
          (V.toPlain.run (stmt, data) (protocol.focalToPlain prover)) =
      V.run stmt data prover := by
  rw [OracleVerifier.run_eq_verifyWith, Verifier.run, simulateQ_bind,
    simulateQ_run_simulate_sampler, routeChallenges_ofLift, routeChallenges_draw,
    simulate_focalToPlain, _root_.map_bind]
  refine Eq.trans ?_ (OracleProtocol.run_focalToPlain protocol _ _ _)
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, ⟨⟩⟩ := r
  simp only [simulateQ_bind, simulateQ_pure, toPlain_verify, simulateQ_routeChallenges_liftComp,
    _root_.map_bind, decisionOn, simulateQ_map, bind_map_left]
  exact bind_congr fun _ => LawfulApplicative.map_pure _ _

/-- The oracle run of `V` against `focalOfPlain prover`, with each transcript sent to the plain
transcript with the same moves, is the plain run of `V.toPlain` against `prover` with its queries
routed to the queries of the oracle run. -/
theorem map_run_focalOfPlain
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (stmt : StmtIn) (data : inputOracles.Data) {ProverOut : Transcript protocol.toPlain → Type}
    (prover : ProverStrategy ambient protocol.toPlain ProverOut) :
    (fun outcome => ⟨protocol.toPlainTranscript outcome.1, outcome.2.1, outcome.2.2⟩) <$>
        V.run stmt data (protocol.focalOfPlain prover) =
      simulateQ (routeChallenges ambient protocol) (V.toPlain.run (stmt, data) prover) := by
  rw [OracleVerifier.run_eq_verifyWith, Verifier.run, simulateQ_bind,
    simulateQ_run_simulate_sampler, routeChallenges_ofLift, routeChallenges_draw,
    simulate_focalOfPlain, _root_.map_bind]
  refine Eq.trans ?_ (OracleProtocol.run_focalOfPlain protocol _ _ _)
  refine bind_congr fun r => ?_
  obtain ⟨tr, out, ⟨⟩⟩ := r
  simp only [simulateQ_bind, simulateQ_pure, toPlain_verify, simulateQ_routeChallenges_liftComp,
    decisionOn, simulateQ_map, bind_map_left]
  rw [OracleProtocol.ofPlainTranscript_toPlainTranscript]
  simp only [_root_.map_bind]
  exact bind_congr fun _ => LawfulApplicative.map_pure _ _

end OracleVerifier

end Interactive
