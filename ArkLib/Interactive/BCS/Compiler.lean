/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Schemes

/-!
# Interactive BCS with sequential batch openings

The prefix replaces each oracle message by its commitment. A single claims message selects
the opening protocols. The verifier checks exact replay before any ambient call. This
strengthens the coverage test in Construction 24.1.1 of [ChiesaYogev2024].

## Main definitions

* `protocol` specifies the commitments, claims and openings.
* `commitProver` transforms the source strategy as it runs.
* `compile` combines that strategy with `verifier`.

## Implementation notes

Only public messages determine which slots occur. The claims determine the opening suffix.
`commitAll` and `remaining` describe the same suffix after sampling the complete source run.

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

/-- Draws for a plain protocol, made using private coins. -/
abbrev Draw (q : ProtocolSpec) := QueryImpl (challengeSpec plainRoles q) ProbComp

/-- An opening prover with private coins, ambient queries and a unit output. -/
abbrev OpeningStrategy (ambient : OracleSpec.{0, 0} ι) (q : ProtocolSpec) :=
  ProverStrategy (unifSpec + ambient) q (fun _ => PUnit)

/-- Append the batch openings in slot order, including empty batches. -/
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
    (c : Claims s r) → Roots s r → Aux s r → (oracleMessageBundle p r).Data →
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

/-- Verify all batches against the published roots, stopping at the first rejection. -/
def openVerifier : {p : OracleProtocolSpec} → (s : Schemes ambient p) → (r : Path p) →
    (c : Claims s r) → Roots s r → Verifier ambient (openings s r c) PUnit PUnit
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

/-- The public claims determine the complete opening suffix. -/
def terminal (s : Schemes ambient p) (r : Path p) : ProtocolSpec :=
  .message (Claims s r) (openings s r)

/-- With a pre-existing root the source path starts after that slot. The claims and
opening suffix still include the slot first. -/
def terminalWithSlot (a : Slot ambient I) (s : Schemes ambient p) (r : Path p) : ProtocolSpec :=
  terminal (prependSlot a s) ⟨(), r⟩

/-- Translate the source moves and attach a continuation at each source path. -/
def front : {p : OracleProtocolSpec} → Schemes ambient p → (Path p → ProtocolSpec) → ProtocolSpec
  | .pure _, _, k => k ⟨⟩
  | .liftBind (.message X) next, s, k =>
    .message X fun x => front (p := next x) (s x) fun r => k ⟨x, r⟩
  | .liftBind (.challenge C) next, s, k =>
    .challenge C (front (p := next ()) s fun r => k ⟨(), r⟩)
  | .liftBind (.oracle _ _) next, s, k =>
    .message s.1.fc.Cm fun _ => front (p := next ()) s.2 fun r => k ⟨(), r⟩

/-- The interactive argument has a commitment prefix and a claims and opening suffix. -/
def protocol (s : Schemes ambient p) : ProtocolSpec := front s (terminal s)

/-- Uniform sampling data for the challenges of a plain protocol. -/
abbrev Samples (q : ProtocolSpec) := ∀ c, SampleableType (challengeSpec plainRoles q c)

/-- Lift the sampling data of each single opening to any ordered batch. -/
@[instance_reducible]
def batchSamples (fc : FunctionalCommitment ambient X I)
    (single : ∀ q, Samples (fc.openProtocolSpec q)) :
    (qs : List I.Query) → Samples (fc.sequentialBatch.openProtocolSpec qs)
  | [] => fun c => c.val.elim
  | q :: qs => combineDraw (m := SampleableType) plainRoles (fc.openProtocolSpec q)
      (fun _ => fc.sequentialBatch.openProtocolSpec qs) (single q)
      (fun _ => batchSamples fc single qs)

/-- Supply sampling data for the single openings at every slot, including public alternatives. -/
abbrev SlotSamples (s : Schemes ambient p) :=
  ∀ (i : Address p) q, Samples ((backend s i).slot.fc.openProtocolSpec q)

/-- Assemble the samplers for the claimed batches along one path. -/
@[instance_reducible]
def openingSamples : {p : OracleProtocolSpec} → (s : Schemes ambient p) →
    SlotSamples s → (r : Path p) → (c : Claims s r) → Samples (openings s r c)
  | .pure _, _, _, _, _ => fun c => c.val.elim
  | .liftBind (.message _) next, s, d, ⟨x, r⟩, c =>
    openingSamples (p := next x) (s x) (fun i => d ⟨x, i⟩) r c
  | .liftBind (.challenge _) next, s, d, ⟨_, r⟩, c =>
    openingSamples (p := next ()) s d r c
  | .liftBind (.oracle _ _) next, s, d, ⟨_, r⟩, c =>
    combineDraw (m := SampleableType) plainRoles (s.1.fc.sequentialBatch.openProtocolSpec c.1.1)
      (fun _ => openings (p := next ()) s.2 r c.2) (batchSamples s.1.fc (d (.inl ())) c.1.1)
      (fun _ => openingSamples (p := next ()) s.2 (fun i => d (.inr i)) r c.2)

/-- A public message selects the sampling data for its continuation. -/
@[instance_reducible]
def messageSamples {A : Type} {k : A → ProtocolSpec} (d : ∀ x, Samples (k x)) :
    Samples (.message A k) := by
  rintro ⟨_ | ⟨x, i⟩, h⟩
  · contradiction
  · exact d x ⟨i, h⟩

/-- Use the source sampling data until the chosen path reaches its continuation. -/
@[instance_reducible]
def frontSamples : {p : OracleProtocolSpec} → (s : Schemes ambient p) →
    (k : Path p → ProtocolSpec) → (∀ c, SampleableType (challengeSpec oracleRoles p c)) →
    (∀ r, Samples (k r)) → Samples (front s k)
  | .pure _, _, _, _, tail => tail ⟨⟩
  | .liftBind (.message _) next, s, k, src, tail =>
    messageSamples fun x => frontSamples (p := next x) (s x) (fun r => k ⟨x, r⟩)
      (fun c => src ⟨.inr ⟨x, c.val⟩, c.property⟩) (fun r => tail ⟨x, r⟩)
  | .liftBind (.challenge _) next, s, k, src, tail => by
    rintro ⟨_ | ⟨⟨⟩, i⟩, h⟩
    · exact src ⟨.inl ⟨⟩, rfl⟩
    · exact frontSamples (p := next ()) s (fun r => k ⟨(), r⟩)
        (fun c => src ⟨.inr ⟨(), c.val⟩, c.property⟩) (fun r => tail ⟨(), r⟩) ⟨i, h⟩
  | .liftBind (.oracle _ _) next, s, k, src, tail =>
    messageSamples fun _ => frontSamples (p := next ()) s.2 (fun r => k ⟨(), r⟩)
      (fun c => src ⟨.inr ⟨(), c.val⟩, c.property⟩) (fun r => tail ⟨(), r⟩)

/-- Use the source samplers through the commitment prefix and the slot samplers for the
batches selected by the claims. Callers can install this family as a local instance. -/
@[instance_reducible]
def protocolSamples (s : Schemes ambient p)
    (src : ∀ c, SampleableType (challengeSpec oracleRoles p c)) (slots : SlotSamples s) :
    Samples (protocol s) :=
  frontSamples s (terminal s) src fun r => messageSamples (openingSamples s slots r)

/-- Split the compiled transcript without assuming any honesty of the prover. -/
def parse : {p : OracleProtocolSpec} → (s : Schemes ambient p) → (k : Path p → ProtocolSpec) →
    Transcript (front s k) → (v : ViewTranscript p) × Roots s v.path × Transcript (k v.path)
  | .pure _, _, _, tr => ⟨⟨⟩, (), tr⟩
  | .liftBind (.message _) next, s, k, ⟨x, tr⟩ =>
    let ⟨v, cm, tail⟩ := parse (p := next x) (s x) (fun r => k ⟨x, r⟩) tr
    ⟨⟨x, v⟩, cm, tail⟩
  | .liftBind (.challenge _) next, s, k, ⟨x, tr⟩ =>
    let ⟨v, cm, tail⟩ := parse (p := next ()) s (fun r => k ⟨(), r⟩) tr
    ⟨⟨x, v⟩, cm, tail⟩
  | .liftBind (.oracle _ _) next, s, k, ⟨root, tr⟩ =>
    let ⟨v, cm, tail⟩ := parse (p := next ()) s.2 (fun r => k ⟨(), r⟩) tr
    ⟨⟨(), v⟩, (root, cm), tail⟩

/-- Run the source strategy, inserting commitments at sends. The continuation receives the
source view, messages, commitments, opening states and original prover output. -/
def commitProver {A D : Type} : {p : OracleProtocolSpec} → (s : Schemes ambient p) →
    (k : Path p → ProtocolSpec) →
    ((v : ViewTranscript p) → (oracleMessageBundle p v.path).Data → Roots s v.path →
      Aux s v.path → A → ProverStrategy (unifSpec + ambient) (k v.path) (fun _ => D)) →
    OracleProverStrategy unifSpec p (fun _ => A) →
    ProverStrategy (unifSpec + ambient) (front s k) (fun _ => D)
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
    let (root, state) ← s.1.fc.commit s.1.pp x
    pure ⟨root, commitProver (p := next ()) s.2 (fun r => k ⟨(), r⟩)
      (fun v d cm aux => f ⟨(), v⟩ (x, d) (root, cm) (state, aux)) tail⟩

variable (s : Schemes ambient p)

/-- Replay with input reads in the clear and the exact domain test on the slot reads. -/
def replay {output : OracleBundle} (V : OracleVerifier p S T B output)
    (input : S × B.Data) (v : ViewTranscript p) (c : Claims s v.path) : Option T :=
  V.checkedReplay input.1 v input.2 (answers s v.path c) (exactDomains s v.path c)

variable (V : OracleVerifier p S T B .empty)

/-- Authenticate the claims only after replay accepts, retaining the original verdict. -/
def verifier : Verifier ambient (protocol s) (S × B.Data) T where
  verify input tr := OptionT.mk do
    let ⟨v, cm, c, proof⟩ := parse s (terminal s) tr
    match replay s V input v c with
    | none => pure none
    | some out =>
      let ok ← ((openVerifier s v.path c cm).verify ⟨⟩ proof).run
      return ok.map fun _ => out

/-- Read the source decision log once, send the resulting table and open it. -/
def finish (input : S × B.Data) (v : ViewTranscript p) (d : (oracleMessageBundle p v.path).Data)
    (cm : Roots s v.path) (aux : Aux s v.path) (out : (T × Unit) × U) :
    ProverStrategy (unifSpec + ambient) (terminal s v.path) (fun _ => T × U) :=
  let reads := OracleVerifier.messageReads (inputOracles := B) (protocol := p) (path := v.path)
    (V.verifyWithLog input.1 v (input.2, d)).2
  let c := claimsFor s v.path d reads
  pure ⟨c, Strategy.mapOutput (fun _ _ => (out.1.1, out.2)) (openProver s v.path c cm aux d)⟩

/-- Compile a reduction with clear input data and no output oracles. -/
def compile (R : OracleReduction p S B W T .empty U) :
    Reduction ambient (protocol s) (S × B.Data) W T U where
  prover input w := commitProver s (terminal s) (finish s R.verifier input)
    (R.prover input.1 input.2 w)
  verifier := verifier s R.verifier

/-- Commit to the messages of a completed source run, preserving order and auxiliary states. -/
def commitAll : {p : OracleProtocolSpec} → (s : Schemes ambient p) → (r : Path p) →
    (oracleMessageBundle p r).Data → OracleComp (unifSpec + ambient) (Roots s r × Aux s r)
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
    QueryImpl (challengeSpec plainRoles (front s k)) ProbComp →
    (v : ViewTranscript p) → Roots s v.path →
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
