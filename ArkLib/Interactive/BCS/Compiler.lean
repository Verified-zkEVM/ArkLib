/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Schemes

/-!
# Interactive BCS with sequential batch openings

In the commit phase, the prover replaces each oracle message with its commitment. A single
claims message selects the opening protocols. The verifier checks exact replay before any
ambient call. This strengthens the coverage test in Construction 24.1.1 of [ChiesaYogev2024].

## Main definitions

* `protocol` combines `commitPhase` with `openingPhase` for the claims and openings.
* `commitProver` transforms the source strategy as it runs.
* `compile` combines that strategy with `verifier`.

## Implementation notes

Only public messages determine which oracle nodes occur. The claims determine the opening
protocols. After sampling the complete source run, `commitAll` and `remaining` describe
the same suffix.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Construction 24.1.1.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  {X S T W U : Type} {I : OracleInterface X} {B : OracleBundle}

/-- Draws for a plain protocol, made using private coins. This is the challenge draw of a plain
protocol spec, with the roles `plainRoles`. `Interactive.ChallengeDraw` is the same kind of object
for an oracle protocol spec, with the roles `oracleRoles`. The two types differ because their
challenge nodes are indexed by different role maps. -/
abbrev Draw (q : ProtocolSpec) := QueryImpl (challengeSpec plainRoles q) ProbComp

/-- An opening prover with private coins, ambient queries and a unit output. -/
abbrev OpeningStrategy (ambient : OracleSpec.{0, 0} ι) (q : ProtocolSpec) :=
  ProverStrategy (unifSpec + ambient) q (fun _ => PUnit)

/-- Append the batch openings in the order of the oracle messages, including empty batches. -/
def openings : {p : OracleProtocolSpec} → (s : Schemes ambient p) → (r : Path p) →
    Claims s r → ProtocolSpec
  | .pure _, _, _, _ => .pure ()
  | .liftBind (.message _) next, s, ⟨x, r⟩, c =>
    openings (p := next x) (s x) r c
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, c =>
    openings (p := next ()) s r c
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, c =>
    (s.1.fc.sequentialBatch.openProtocolSpec c.1.1).append fun _ =>
      openings (p := next ()) s.2 r c.2

/-- The honest strategy opens each batch using the state retained at commitment time. -/
def openProver : {p : OracleProtocolSpec} → (s : Schemes ambient p) → (r : Path p) →
    (c : Claims s r) → Commitments s r → Aux s r → (oracleMessageBundle p r).Data →
    ProverStrategy (unifSpec + ambient) (openings s r c) (fun _ => PUnit)
  | .pure _, _, _, _, _, _, _ => pure ⟨⟩
  | .liftBind (.message _) next, s, ⟨x, r⟩, c, cm, aux, d =>
    openProver (p := next x) (s x) r c cm aux d
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, c, cm, aux, d =>
    openProver (p := next ()) s r c cm aux d
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, c, cm, aux, d =>
    Generic.ProverStrategy.append (s₁ := s.1.fc.sequentialBatch.openProtocolSpec c.1.1)
      (s₂ := fun _ => openings (p := next ()) s.2 r c.2) (Out := fun _ => PUnit)
      (s.1.fc.sequentialBatch.prover c.1.1 s.1.pp cm.1 c.1.2 d.1 aux.1)
      fun _ _ => pure (openProver (p := next ()) s.2 r c.2 cm.2 aux.2 d.2)

/-- Verify all batches against the published commitments, stopping at the first rejection. -/
def openVerifier : {p : OracleProtocolSpec} → (s : Schemes ambient p) → (r : Path p) →
    (c : Claims s r) → Commitments s r → Verifier ambient (openings s r c) PUnit PUnit
  | .pure _, _, _, _, _ => ⟨fun _ _ => pure ⟨⟩⟩
  | .liftBind (.message _) next, s, ⟨x, r⟩, c, cm =>
    openVerifier (p := next x) (s x) r c cm
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, c, cm =>
    openVerifier (p := next ()) s r c cm
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, c, cm =>
    Verifier.append (protocol₁ := s.1.fc.sequentialBatch.openProtocolSpec c.1.1)
      (protocol₂ := fun _ => openings (p := next ()) s.2 r c.2)
      ⟨fun _ => (s.1.fc.sequentialBatch.verifier c.1.1).verify (s.1.pp, cm.1, c.1.2)⟩
      fun _ => openVerifier (p := next ()) s.2 r c.2 cm.2

/-- The opening phase starts with public claims that determine all subsequent openings. -/
def openingPhase (s : Schemes ambient p) (r : Path p) : ProtocolSpec :=
  .message (Claims s r) (openings s r)

/-- For a pre-existing commitment, the source path starts after the corresponding oracle
node. The claims and openings for that node come first. -/
def openingPhaseWithScheme (a : Scheme ambient I) (s : Schemes ambient p) (r : Path p) :
    ProtocolSpec :=
  openingPhase (prependScheme a s) ⟨(), r⟩

/-- Translate the source moves and attach a continuation at each source path. -/
def commitPhase : {p : OracleProtocolSpec} → Schemes ambient p →
    (Path p → ProtocolSpec) → ProtocolSpec
  | .pure _, _, k => k ⟨⟩
  | .liftBind (.message X) next, s, k =>
    .message X fun x => commitPhase (p := next x) (s x) fun r => k ⟨x, r⟩
  | .liftBind (.challenge C) next, s, k =>
    .challenge C (commitPhase (p := next ()) s fun r => k ⟨(), r⟩)
  | .liftBind (.oracle _ _) next, s, k =>
    .message s.1.fc.Cm fun _ => commitPhase (p := next ()) s.2 fun r => k ⟨(), r⟩

/-- The commit phase precedes the opening phase, which includes the claims and openings. -/
def protocol (s : Schemes ambient p) : ProtocolSpec := commitPhase s (openingPhase s)

/-- Uniform sampling data for the challenges of a plain protocol. -/
abbrev SampleableChallenges (q : ProtocolSpec) := ∀ c, SampleableType (challengeSpec plainRoles q c)

/-- Lift the sampling data of each single opening to any ordered batch. -/
@[instance_reducible]
def batchSampleable (fc : FunctionalCommitment ambient X I)
    (single : ∀ q, SampleableChallenges (fc.openProtocolSpec q)) :
    (qs : List I.Query) → SampleableChallenges (fc.sequentialBatch.openProtocolSpec qs)
  | [] => fun c => c.val.elim
  | q :: qs => combineDraw (m := SampleableType) plainRoles (fc.openProtocolSpec q)
      (fun _ => fc.sequentialBatch.openProtocolSpec qs) (single q)
      (fun _ => batchSampleable fc single qs)

/-- Supply sampling data for single openings at every oracle node on every public branch. -/
abbrev OpeningSampleable (s : Schemes ambient p) :=
  ∀ (i : OracleNode p) q, SampleableChallenges ((oracleScheme s i).scheme.fc.openProtocolSpec q)

/-- Assemble the samplers for the claimed batches along one path. -/
@[instance_reducible]
def openingsSampleable : {p : OracleProtocolSpec} → (s : Schemes ambient p) →
    OpeningSampleable s → (r : Path p) → (c : Claims s r) → SampleableChallenges (openings s r c)
  | .pure _, _, _, _, _ => fun c => c.val.elim
  | .liftBind (.message _) next, s, d, ⟨x, r⟩, c =>
    openingsSampleable (p := next x) (s x) (fun i => d ⟨x, i⟩) r c
  | .liftBind (.challenge _) next, s, d, ⟨_, r⟩, c =>
    openingsSampleable (p := next ()) s d r c
  | .liftBind (.oracle _ _) next, s, d, ⟨_, r⟩, c =>
    combineDraw (m := SampleableType) plainRoles (s.1.fc.sequentialBatch.openProtocolSpec c.1.1)
      (fun _ => openings (p := next ()) s.2 r c.2) (batchSampleable s.1.fc (d (.inl ())) c.1.1)
      (fun _ => openingsSampleable (p := next ()) s.2 (fun i => d (.inr i)) r c.2)

/-- A public message selects the sampling data for its continuation. -/
@[instance_reducible]
def messageSampleable {A : Type} {k : A → ProtocolSpec} (d : ∀ x, SampleableChallenges (k x)) :
    SampleableChallenges (.message A k) := by
  rintro ⟨_ | ⟨x, i⟩, h⟩
  · contradiction
  · exact d x ⟨i, h⟩

/-- Use the source sampling data until the chosen path reaches its continuation. -/
@[instance_reducible]
def commitPhaseSampleable : {p : OracleProtocolSpec} → (s : Schemes ambient p) →
    (k : Path p → ProtocolSpec) → (∀ c, SampleableType (challengeSpec oracleRoles p c)) →
    (∀ r, SampleableChallenges (k r)) → SampleableChallenges (commitPhase s k)
  | .pure _, _, _, _, tail => tail ⟨⟩
  | .liftBind (.message _) next, s, k, src, tail =>
    messageSampleable fun x => commitPhaseSampleable (p := next x) (s x) (fun r => k ⟨x, r⟩)
      (fun c => src ⟨.inr ⟨x, c.val⟩, c.property⟩) (fun r => tail ⟨x, r⟩)
  | .liftBind (.challenge _) next, s, k, src, tail => by
    rintro ⟨_ | ⟨⟨⟩, i⟩, h⟩
    · exact src ⟨.inl ⟨⟩, rfl⟩
    · exact commitPhaseSampleable (p := next ()) s (fun r => k ⟨(), r⟩)
        (fun c => src ⟨.inr ⟨(), c.val⟩, c.property⟩) (fun r => tail ⟨(), r⟩) ⟨i, h⟩
  | .liftBind (.oracle _ _) next, s, k, src, tail =>
    messageSampleable fun _ => commitPhaseSampleable (p := next ()) s.2 (fun r => k ⟨(), r⟩)
      (fun c => src ⟨.inr ⟨(), c.val⟩, c.property⟩) (fun r => tail ⟨(), r⟩)

/-- Use the source samplers in the commit phase and the per-oracle samplers for the batches
selected by the claims. Callers can install this family as a local instance. -/
@[instance_reducible]
def protocolSampleable (s : Schemes ambient p)
    (src : ∀ c, SampleableType (challengeSpec oracleRoles p c))
    (openingSampleable : OpeningSampleable s) :
    SampleableChallenges (protocol s) :=
  commitPhaseSampleable s (openingPhase s) src fun r =>
    messageSampleable (openingsSampleable s openingSampleable r)

/-- Split the compiled transcript without assuming any honesty of the prover. -/
def parse : {p : OracleProtocolSpec} → (s : Schemes ambient p) → (k : Path p → ProtocolSpec) →
    Transcript (commitPhase s k) →
      (v : ViewTranscript p) × Commitments s v.path × Transcript (k v.path)
  | .pure _, _, _, tr => ⟨⟨⟩, (), tr⟩
  | .liftBind (.message _) next, s, k, ⟨x, tr⟩ =>
    let ⟨v, cm, tail⟩ := parse (p := next x) (s x) (fun r => k ⟨x, r⟩) tr
    ⟨⟨x, v⟩, cm, tail⟩
  | .liftBind (.challenge _) next, s, k, ⟨x, tr⟩ =>
    let ⟨v, cm, tail⟩ := parse (p := next ()) s (fun r => k ⟨(), r⟩) tr
    ⟨⟨x, v⟩, cm, tail⟩
  | .liftBind (.oracle _ _) next, s, k, ⟨cm, tr⟩ =>
    let ⟨v, cms, tail⟩ := parse (p := next ()) s.2 (fun r => k ⟨(), r⟩) tr
    ⟨⟨(), v⟩, (cm, cms), tail⟩

/-- Run the source strategy, inserting commitments at sends. The continuation receives the
source view, messages, commitments, opening states and original prover output. -/
def commitProver {A D : Type} : {p : OracleProtocolSpec} → (s : Schemes ambient p) →
    (k : Path p → ProtocolSpec) →
    ((v : ViewTranscript p) → (oracleMessageBundle p v.path).Data → Commitments s v.path →
      Aux s v.path → A → ProverStrategy (unifSpec + ambient) (k v.path) (fun _ => D)) →
    OracleProverStrategy unifSpec p (fun _ => A) →
    ProverStrategy (unifSpec + ambient) (commitPhase s k) (fun _ => D)
  | .pure _, _, _, f, P => Strategy.joinSlot
      (f ⟨⟩ () () () <$> liftComp (show ProbComp A from P) (unifSpec + ambient))
  | .liftBind (.message _) next, s, k, f, P => do
    let ⟨x, tail⟩ ← liftComp (show ProbComp _ from P) (unifSpec + ambient)
    pure ⟨x, commitProver (p := next x) (s x) (fun r => k ⟨x, r⟩)
      (fun v => f ⟨x, v⟩) tail⟩
  | .liftBind (.challenge _) next, s, k, f, P => do
    let more ← liftComp (show ProbComp _ from P) (unifSpec + ambient)
    pure fun x => commitProver (p := next ()) s (fun r => k ⟨(), r⟩)
      (fun v => f ⟨x, v⟩) (more x)
  | .liftBind (.oracle _ _) next, s, k, f, P => do
    let ⟨x, tail⟩ ← liftComp (show ProbComp _ from P) (unifSpec + ambient)
    let (cm, state) ← s.1.fc.commit s.1.pp x
    pure ⟨cm, commitProver (p := next ()) s.2 (fun r => k ⟨(), r⟩)
      (fun v d cms aux => f ⟨(), v⟩ (x, d) (cm, cms) (state, aux)) tail⟩

variable (s : Schemes ambient p)

/-- Replay with input reads in the clear and check the exact domain of reads for each
oracle message. -/
def replay {output : OracleBundle} (V : OracleVerifier p S T B output)
    (input : S × B.Data) (v : ViewTranscript p) (c : Claims s v.path) : Option T :=
  V.checkedReplay input.1 v input.2 (answers s v.path c) (exactDomains s v.path c)

variable (V : OracleVerifier p S T B .empty)

/-- Authenticate the claims only after replay accepts, retaining the original verdict. -/
def verifier : Verifier ambient (protocol s) (S × B.Data) T where
  verify input tr := OptionT.mk do
    let ⟨v, cm, c, proof⟩ := parse s (openingPhase s) tr
    match replay s V input v c with
    | none => pure none
    | some out =>
      let ok ← ((openVerifier s v.path c cm).verify ⟨⟩ proof).run
      return ok.map fun _ => out

/-- Read the source decision log once, send the resulting table and open it. -/
def finish (input : S × B.Data) (v : ViewTranscript p) (d : (oracleMessageBundle p v.path).Data)
    (cm : Commitments s v.path) (aux : Aux s v.path) (out : (T × Unit) × U) :
    ProverStrategy (unifSpec + ambient) (openingPhase s v.path) (fun _ => T × U) :=
  let reads := OracleVerifier.messageReads (inputOracles := B) (protocol := p) (path := v.path)
    (V.verifyWithLog input.1 v (input.2, d)).2
  let c := claimsFor s v.path d reads
  pure ⟨c, Strategy.mapOutput (fun _ _ => (out.1.1, out.2)) (openProver s v.path c cm aux d)⟩

/-- Compile a reduction with clear input data and no output oracles. -/
def compile (R : OracleReduction p S B W T .empty U) :
    Reduction ambient (protocol s) (S × B.Data) W T U where
  prover input w := commitProver s (openingPhase s) (finish s R.verifier input)
    (R.prover input.1 input.2 w)
  verifier := verifier s R.verifier

/-- Commit to the messages of a completed source run, preserving order and auxiliary states. -/
def commitAll : {p : OracleProtocolSpec} → (s : Schemes ambient p) → (r : Path p) →
    (oracleMessageBundle p r).Data → OracleComp (unifSpec + ambient) (Commitments s r × Aux s r)
  | .pure _, _, _, _ => pure ((), ())
  | .liftBind (.message _) next, s, ⟨x, r⟩, d =>
    commitAll (p := next x) (s x) r d
  | .liftBind (.challenge _) next, s, ⟨_, r⟩, d =>
    commitAll (p := next ()) s r d
  | .liftBind (.oracle _ _) next, s, ⟨_, r⟩, d =>
    do
      let (cm, aux) ← s.1.fc.commit s.1.pp d.1
      let (cms, states) ← commitAll (p := next ()) s.2 r d.2
      return ((cm, cms), (aux, states))

/-- Restrict the compiled sampler to the suffix selected by the view and commitments. -/
def remaining : {p : OracleProtocolSpec} → (s : Schemes ambient p) → (k : Path p → ProtocolSpec) →
    QueryImpl (challengeSpec plainRoles (commitPhase s k)) ProbComp →
    (v : ViewTranscript p) → Commitments s v.path →
      QueryImpl (challengeSpec plainRoles (k v.path)) ProbComp
  | .pure _, _, _, draw, _, _ => draw
  | .liftBind (.message _) next, s, k, draw, ⟨x, v⟩, cm =>
    remaining (p := next x) (s x) (fun r => k ⟨x, r⟩)
      ⟨fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩⟩ v cm
  | .liftBind (.challenge _) next, s, k, draw, ⟨_, v⟩, cm =>
    remaining (p := next ()) s (fun r => k ⟨(), r⟩)
      ⟨fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩⟩ v cm
  | .liftBind (.oracle _ _) next, s, k, draw, ⟨_, v⟩, cm =>
    remaining (p := next ()) s.2 (fun r => k ⟨(), r⟩)
      ⟨fun c => draw ⟨.inr ⟨cm.1, c.val⟩, c.property⟩⟩ v cm.2

end Interactive.BCS
