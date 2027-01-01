/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.Compiler
public import ArkLib.Interactive.Security.Adaptive
public import ArkLib.Interactive.Security.Implications.RandomInput

/-!
# Online extraction and the interactive BCS reduction

The prover in Lemma 24.3.2 of [ChiesaYogev2024] simulates the same world from input choice
through the final opening. Each extraction game has its own adversary. It publishes the
commitment at the original send and delegates only that game's batch to the challenger.

## Main definitions

* `reductionProver` runs the adaptive prover and extracts the messages online.
* `ExtractionGames.ofNodes` assigns one game to each oracle node.
* `ExtractionGames.error` is a possibly infinite sum in `ℝ≥0∞` over all game labels.
* `gameOpenings` replays the claims and selects a batch if replay succeeds.
* `adversary` submits the batch of one selected oracle node.
* `traceRun` records the input, prover log segments and verdict.

## Implementation notes

Mutually exclusive branches can share an extraction game. Each game selects at most one
publication per path. The selector uses equality of oracle schemes to transport opening
strategies and commitments to the chosen game.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Lemma 24.3.2.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.BCS

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {p : OracleProtocolSpec}
  {X S T W U : Type} {I : OracleInterface X} {B : OracleBundle}

open FunctionalCommitment

/-- The private simulation carries the state of the world and the cumulative prover log. -/
abbrev Memory (world : StatefulOracle unifSpec ambient) := world.State × QueryLog ambient

/-- Forward coins without recording them. Log each world answer immediately. -/
def logging (world : StatefulOracle unifSpec ambient) :
    QueryImpl (unifSpec + ambient) (StateT (Memory world) ProbComp) where
  toFun
  | .inl q => fun st => do
    let a ← liftM (unifSpec.query q)
    return (a, st)
  | .inr q => fun st => do
    let (a, state) ← (world.impl q).run st.1
    return (a, state, st.2 ++ [⟨q, a⟩])

/-- On each send, simulate the argument prover through that move. At the source leaf
the reduction plays the entire remaining argument locally, including the leaf action. -/
def project (world : StatefulOracle unifSpec ambient) {A : Type} :
    {p : OracleProtocolSpec} → (s : Schemes ambient p) → Extractors s →
    (k : Path p → ProtocolSpec) → Draw (commitPhase s k) → Memory world →
    ProverStrategy (unifSpec + ambient) (commitPhase s k) (fun _ => A) →
    OracleProverStrategy unifSpec p (fun _ => A)
  | .pure _, _, _, k, draw, mem, P => do
    let ⟨_, result, _⟩ ← Interaction.TwoParty.Lens.run (k ⟨⟩)
      (Generic.ProverStrategy.simulateWithState (logging world) mem P)
      (sampler plainRoles _ draw)
    return result.1
  | .liftBind (.message _) next, s, d, k, draw, mem, P => do
    let (⟨x, tail⟩, st) ← (simulateQ (logging world) (show OracleComp _ _ from P)).run mem
    pure ⟨x, project world (p := next x) (s x) (fun i => d ⟨x, i⟩) (fun r => k ⟨x, r⟩)
      ⟨fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩⟩ st tail⟩
  | .liftBind (.challenge _) next, s, d, k, draw, mem, P => do
    let (more, st) ← (simulateQ (logging world) (show OracleComp _ _ from P)).run mem
    pure fun x => project world (p := next ()) s d (fun r => k ⟨(), r⟩)
      ⟨fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩⟩ st (more x)
  | .liftBind (.oracle _ _) next, s, d, k, draw, mem, P => do
    let (⟨cm, tail⟩, st) ← (simulateQ (logging world) (show OracleComp _ _ from P)).run mem
    let data := (d (.inl ())).extract s.1.pp cm st.2
    pure ⟨data, project world (p := next ()) s.2 (fun i => d (.inr i)) (fun r => k ⟨(), r⟩)
      ⟨fun c => draw ⟨.inr ⟨cm, c.val⟩, c.property⟩⟩ st tail⟩

variable (s : Schemes ambient p) (d : Budgets s) (world : StatefulOracle unifSpec ambient)
  {O : Transcript (protocol s) → Type}

/-- Choose the public input in the same private simulation that will run the prover. -/
def choose (adv : AdaptiveProver ambient X (protocol s) O) :
    ProbComp (X × adv.State × Memory world) := do
  let initial ← world.init
  let ((input, state), mem) ← (simulateQ (logging world) adv.choose).run (initial, [])
  return (input, state, mem)

/-- The record at a leaf preserves the argument output for decoding even when it depends
on the transcript. -/
abbrev Record (X : Type) (q : ProtocolSpec) (O : Transcript q → Type) :=
  X × (tr : Transcript q) × O tr

/-- The IOP prover forwards challenges, extracts at each publication, and retains the
compiled transcript and output for the source decoder. -/
def reductionProver (e : Extractors s)
    [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)]
    (adv : AdaptiveProver ambient X (protocol s) O) (input : X) (state : adv.State × Memory world) :
    OracleProverStrategy unifSpec p (fun _ => Record X (protocol s) O) :=
  project world s e (openingPhase s) (challengeQueryImpl plainRoles (protocol s)) state.2
    (Strategy.mapOutput (fun tr out => (input, ⟨tr, out⟩)) (adv.prover input state.1))

/-- Rebuild a full source transcript. The log selector counts public sends and commitments,
but skips challenges. A constant selector implements extraction from the final log. -/
def rebuild : {p : OracleProtocolSpec} → (s : Schemes ambient p) → Extractors s →
    (v : ViewTranscript p) → Commitments s v.path → (ℕ → QueryLog ambient) → OracleTranscript p
  | .pure _, _, _, _, _, _ => ⟨⟩
  | .liftBind (.message _) next, s, d, ⟨x, v⟩, cm, logs =>
    ⟨x, rebuild (p := next x) (s x) (fun i => d ⟨x, i⟩) v cm (fun n => logs (n+1))⟩
  | .liftBind (.challenge _) next, s, d, ⟨x, v⟩, cm, logs =>
    ⟨x, rebuild (p := next ()) s d v cm logs⟩
  | .liftBind (.oracle _ _) next, s, d, ⟨_, v⟩, cm, logs =>
    ⟨(d (.inl ())).extract s.1.pp cm.1 (logs 0),
      rebuild (p := next ()) s.2 (fun i => d (.inr i)) v cm.2 (fun n => logs (n+1))⟩

/-- The oracle nodes on a completed path, in publication order. -/
def oracleNodes : {p : OracleProtocolSpec} → Path p → List (OracleNode p)
  | .pure _, _ => []
  | .liftBind (.message _) next, ⟨x, r⟩ => (oracleNodes (p := next x) r).map (Sigma.mk x)
  | .liftBind (.challenge _) next, ⟨_, r⟩ => oracleNodes (p := next ()) r
  | .liftBind (.oracle _ _) next, ⟨_, r⟩ => .inl () :: (oracleNodes (p := next ()) r).map Sum.inr

/-- Bound distinct queries separately at every oracle node on the given path. -/
def ReadsWithin : {p : OracleProtocolSpec} → (s : Schemes ambient p) → Budgets s →
    (r : Path p) → List (oracleMessageBundle p r).Query → Prop
  | .pure _, _, _, _, _ => True
  | .liftBind (.message _) next, s, d, ⟨x, r⟩, qs =>
    ReadsWithin (p := next x) (s x) (fun i => d ⟨x, i⟩) r qs
  | .liftBind (.challenge _) next, s, d, ⟨_, r⟩, qs => ReadsWithin (p := next ()) s d r qs
  | .liftBind (.oracle _ _) next, s, d, ⟨_, r⟩, qs =>
    (distinct s.1.eqQ qs).length ≤ (d (.inl ())).reads ∧
      ReadsWithin (p := next ()) s.2 (fun i => d (.inr i)) r (qs.filterMap Sum.getRight?)

/-- The bounds apply to every supported decision log, including inconsistent replies. -/
def ReadBound (V : OracleVerifier p S T B .empty) : Prop :=
  ∀ x v result log, (result, log) ∈ support (V.verify x v).run.withQueryLog →
    ReadsWithin s d v.path (OracleVerifier.messageReads (protocol := p) (inputOracles := B)
      (path := v.path) log)

/-- Mark the oracle nodes that use a given extraction game. Equality of oracle schemes
transports the dependent commitment and opening types to that game. -/
abbrev NodeSelection (s : Schemes ambient p) (b : OracleScheme ambient) :=
  (i : OracleNode p) → Option (PLift (oracleScheme s i = b))

/-- A family of games can share one label across mutually exclusive public branches.
The label determines the oracle scheme and its extraction budget. -/
structure ExtractionGames (s : Schemes ambient p) (d : Budgets s) where
  /-- Game identifiers. -/
  J : Type
  /-- Compare labels to test whether this game handles the current oracle node. -/
  eqJ : DecidableEq J
  /-- Index the games independently of the actual prover. -/
  label : OracleNode p → J
  /-- A game handles at most one publication per path. -/
  unique : ∀ r : Path p, ((oracleNodes (p := p) r).map label).Nodup
  /-- The oracle scheme shared by all nodes with a given label. -/
  game : J → OracleScheme ambient
  /-- The corresponding online extractor and bounds. -/
  budget : ∀ j, Budget (game j)
  /-- Oracle nodes with a common label use identical algorithms, parameters and charges. -/
  same : ∀ i, (⟨oracleScheme s i, d i⟩ : (b : OracleScheme ambient) × Budget b) =
    ⟨game (label i), budget (label i)⟩
  /-- Actual extraction bound before accounting for public choices. -/
  rate : J → ℕ → ℕ → ℕ → ℝ≥0∞

/-- Sum the extraction losses of all games, including mutually exclusive alternatives. -/
noncomputable def ExtractionGames.error {s : Schemes ambient p} {d : Budgets s}
    (C : ExtractionGames s d) (t : ℕ) : ℝ≥0∞ :=
  ∑' j, C.rate j t ((C.budget j).reads * (C.budget j).cost) 1

/-- Each oracle message on a path corresponds to a distinct node in the protocol tree. -/
theorem oracleNodes_nodup : {p : OracleProtocolSpec} → (r : Path p) →
    (oracleNodes (p := p) r).Nodup
  | .pure _, _ => List.nodup_nil
  | .liftBind (.message _) next, ⟨x, r⟩ => by
    rw [oracleNodes]
    exact (oracleNodes_nodup (p := next x) r).map sigma_mk_injective
  | .liftBind (.challenge _) next, ⟨_, r⟩ => oracleNodes_nodup (p := next ()) r
  | .liftBind (.oracle _ _) next, ⟨_, r⟩ => by
    rw [oracleNodes, List.nodup_cons]
    refine ⟨?_, (oracleNodes_nodup (p := next ()) r).map Sum.inr_injective⟩
    intro h
    obtain ⟨_, _, he⟩ := List.mem_map.mp h
    contradiction

/-- Assign a separate game to every oracle message, including those on alternative branches. -/
def ExtractionGames.ofNodes [DecidableEq (OracleNode p)] (rate : OracleNode p → ℕ → ℕ → ℕ → ℝ≥0∞) :
    ExtractionGames s d where
  J := OracleNode p
  eqJ := inferInstance
  label := id
  unique r := by simpa using oracleNodes_nodup (p := p) r
  game := oracleScheme s
  budget := d
  same _ := rfl
  rate := rate

/-- With one extraction game per oracle node, the sum counts each node once at its
own verification budget. -/
theorem ExtractionGames.error_ofNodes [DecidableEq (OracleNode p)]
    (rate : OracleNode p → ℕ → ℕ → ℕ → ℝ≥0∞)
    (t : ℕ) :
    (ExtractionGames.ofNodes s d rate).error t = ∑' i, rate i t ((d i).reads * (d i).cost) 1 := rfl

/-- Select one game and prove that each marked oracle node uses its oracle scheme. -/
def ExtractionGames.mark {s : Schemes ambient p} {d : Budgets s}
    (C : ExtractionGames s d) (j : C.J) :
    NodeSelection s (C.game j) := fun i =>
  letI := C.eqJ
  if h : C.label i = j then some ⟨(congrArg Sigma.fst (C.same i)).trans (congrArg C.game h)⟩
  else none

/-- A check has the same acceptance probability after any preceding ambient computation.
In a lazy random oracle, earlier reads only expose entries of the same random table. -/
def Stable (b : OracleScheme ambient) : Prop :=
  ∀ (st : world.State) (before : OracleComp ambient Unit) (cm : b.scheme.fc.Cm)
    (c : Claim b.iface) (tr : Transcript (b.scheme.fc.sequentialBatch.openProtocolSpec c.1)),
    let check := ((b.scheme.fc.sequentialBatch.verifier c.1).verify (b.scheme.pp, cm, c.2) tr).run
    Pr{let z ← (simulateQ world.impl (before >>= fun _ => check)).run' st}[z.isSome] =
      Pr{let z ← (simulateQ world.impl check).run' st}[z.isSome]

/-- Bound every single check for every parameter, including rejected transcripts. -/
def CheckBound (b : OracleScheme ambient) (cost : ℕ) : Prop :=
  ∀ q pp cm ans tr, IsQueryBoundP ((b.scheme.fc.verifier q).verify (pp, cm, ans) tr).run
    (fun _ => True) cost

/-- Each game has deterministic setup, stable checks with bounded query cost, and batch
`OnlineExtractability` at its stated rate under fresh uniform challenges. -/
def OnlineExtractable (C : ExtractionGames s d) : Prop :=
  ∀ j, let b := C.game j
       let a := C.budget j
       b.scheme.fc.setup = pure b.scheme.pp ∧ Stable world b ∧ CheckBound b a.cost ∧
       ∃ inst : ∀ q c, SampleableType
          (challengeSpec plainRoles (b.scheme.fc.sequentialBatch.openProtocolSpec q) c),
         letI := inst
         b.scheme.fc.sequentialBatch.OnlineExtractability world.init world.impl
           (ChallengeSampler.uniform _) a.ext (C.rate j)

/-- Run the remaining interaction with private draws, including the last prover action. -/
def runRemainder {q : ProtocolSpec} (draw : Draw q) (P : OpeningStrategy ambient q) :
    OracleComp (unifSpec + ambient) PUnit := do
  let _ ← Interaction.TwoParty.Lens.run q P
    (sampler plainRoles _ fun i => liftCompLeft (draw i))
  pure ⟨⟩

/-- Submit a single batch and run all later opening moves inside the chain's leaf action.
The challenger's draws replace only those of this particular batch. -/
def submitBatch (b : OracleScheme ambient) (c : Claim b.iface) (tail : ProtocolSpec)
    (draw : Draw ((b.scheme.fc.sequentialBatch.openProtocolSpec c.1).append fun _ => tail))
    (P : OpeningStrategy ambient
      ((b.scheme.fc.sequentialBatch.openProtocolSpec c.1).append fun _ => tail)) :
    b.scheme.fc.sequentialBatch.OnlineOpenings :=
  let q := b.scheme.fc.sequentialBatch.openProtocolSpec c.1
  let first := Focal.splitPrefix (s₁ := q) (s₂ := fun _ => tail) (Out := fun _ => PUnit) P
  ⟨1, fun _ => 0, pure ⟨c, Generic.ProverStrategy.append (s₁ := q)
    (s₂ := fun _ => ProtocolSpec.done) (Out := fun _ => PUnit) first fun tr more =>
      pure (runRemainder (q := tail) ⟨suffixDraw plainRoles q (fun _ => tail) draw
        (Generic.Transcript.path (roles := plainRoles) (s := q) tr)⟩ more)⟩⟩

/-- Skip unmarked batches by playing them locally, then submit the selected batch. -/
def selectBatch (b : OracleScheme ambient) : {p : OracleProtocolSpec} →
    (s : Schemes ambient p) → NodeSelection s b → (r : Path p) → (c : Claims s r) →
    Draw (openings s r c) → OpeningStrategy ambient (openings s r c) →
    OracleComp (unifSpec + ambient) b.scheme.fc.sequentialBatch.OnlineOpenings
  | .pure _, _, _, _, _, _, P => pure ⟨0, Fin.elim0, P⟩
  | .liftBind (.message _) next, s, m, ⟨x, r⟩, c, draw, P =>
    selectBatch b (p := next x) (s x) (fun i => m ⟨x, i⟩) r c draw P
  | .liftBind (.challenge _) next, s, m, ⟨_, r⟩, c, draw, P =>
    selectBatch b (p := next ()) s m r c draw P
  | .liftBind (.oracle X I) next, s, m, ⟨_, r⟩, c, draw, P => do
    let q := s.1.fc.sequentialBatch.openProtocolSpec c.1.1
    let tail := openings (p := next ()) s.2 r c.2
    match m (.inl ()) with
    | some h =>
      let plan := submitBatch (ambient := ambient) ⟨X, I, s.1⟩ c.1 tail draw P
      return cast (congrArg
        (fun z : OracleScheme ambient => z.scheme.fc.sequentialBatch.OnlineOpenings) h.down) plan
    | none =>
      let first := Focal.splitPrefix (s₁ := q) (s₂ := fun _ => tail) (Out := fun _ => PUnit) P
      let ⟨tr, more, _⟩ ← Interaction.TwoParty.Lens.run q first
        (sampler plainRoles q fun i =>
          liftCompLeft (prefixDraw plainRoles q (fun _ => tail) draw i))
      selectBatch b (p := next ()) s.2 (fun i => m (.inr i)) r c.2
        ⟨suffixDraw plainRoles q (fun _ => tail) draw
          (Generic.Transcript.path (roles := plainRoles) (s := q) tr)⟩ more

/-- Simulate the commit phase and call the publication oracle at each marked send.
The continuation at a source leaf has no access to that oracle. -/
def publishSelected (b : OracleScheme ambient) :
    {p : OracleProtocolSpec} → (s : Schemes ambient p) →
    NodeSelection s b → (k : Path p → ProtocolSpec) →
    Draw (commitPhase s k) → OpeningStrategy ambient (commitPhase s k) →
    ((v : ViewTranscript p) → Draw (k v.path) → OpeningStrategy ambient (k v.path) →
      OracleComp (unifSpec + ambient) b.scheme.fc.sequentialBatch.OnlineOpenings) →
    OracleComp (unifSpec + ambient + (b.scheme.fc.Cm →ₒ Unit))
      b.scheme.fc.sequentialBatch.OnlineOpenings
  | .pure _, _, _, _, draw, P, f => liftCompLeft (f ⟨⟩ draw P)
  | .liftBind (.message _) next, s, m, k, draw, P, f => do
    let ⟨x, tail⟩ ← liftCompLeft (show OracleComp (unifSpec + ambient) _ from P)
    publishSelected b (p := next x) (s x) (fun i => m ⟨x, i⟩) (fun r => k ⟨x, r⟩)
      ⟨fun c => draw ⟨.inr ⟨x, c.val⟩, c.property⟩⟩ tail (fun v => f ⟨x, v⟩)
  | .liftBind (.challenge _) next, s, m, k, draw, P, f => do
    let more ← liftCompLeft (show OracleComp (unifSpec + ambient) _ from P)
    let x ← liftCompLeft (liftCompLeft (draw ⟨.inl ⟨⟩, rfl⟩) :
      OracleComp (unifSpec + ambient) _)
    publishSelected b (p := next ()) s m (fun r => k ⟨(), r⟩)
      ⟨fun c => draw ⟨.inr ⟨(), c.val⟩, c.property⟩⟩ (more x) (fun v => f ⟨x, v⟩)
  | .liftBind (.oracle _ _) next, s, m, k, draw, P, f => do
    let ⟨cm, tail⟩ ← liftCompLeft (show OracleComp (unifSpec + ambient) _ from P)
    if let some h := m (.inl ()) then
      let cm := cast (congrArg (fun z : OracleScheme ambient => z.scheme.fc.Cm) h.down) cm
      let _ ← QueryImpl.id' (unifSpec + ambient + (b.scheme.fc.Cm →ₒ Unit)) (.inr cm)
    publishSelected b (p := next ()) s.2 (fun i => m (.inr i)) (fun r => k ⟨(), r⟩)
      ⟨fun c => draw ⟨.inr ⟨cm, c.val⟩, c.property⟩⟩ tail (fun v => f ⟨(), v⟩)

/-- Submit a selected batch only if the verifier can reproduce the decision on the
claimed answers and the claimed domains match the logged reads. -/
def gameOpenings (b : OracleScheme ambient) (s : Schemes ambient p) (m : NodeSelection s b)
    (V : OracleVerifier p S T B .empty) (input : S × B.Data) (v : ViewTranscript p)
    (draw : Draw (openingPhase s v.path)) (P : OpeningStrategy ambient (openingPhase s v.path)) :
    OracleComp (unifSpec + ambient) b.scheme.fc.sequentialBatch.OnlineOpenings := do
  let ⟨c, more⟩ ← P
  let draws : Draw (openings s v.path c) :=
    ⟨fun i => draw ⟨.inr ⟨c, i.val⟩, i.property⟩⟩
  match replay s V input v c with
  | some _ => selectBatch b s m v.path c draws more
  | none => pure ⟨0, Fin.elim0, runRemainder draws more⟩

variable (V : OracleVerifier p S T B .empty)
  [∀ c, SampleableType (challengeSpec plainRoles (protocol s) c)]
  (adv : AdaptiveProver ambient (S × B.Data) (protocol s) O)

/-- Simulate the chooser and publish every marked commitment. After successful replay,
delegate the first marked batch. Failed replay still runs the suffix but submits no claims.
For `C.mark j`, `C.unique` guarantees at most one publication per path for game `j`.
An arbitrary selector need not satisfy this restriction. -/
def adversary (b : OracleScheme ambient) (m : NodeSelection s b) :
    b.scheme.fc.sequentialBatch.OnlineAdversary :=
  fun _ => do
    let (input, state) ← liftCompLeft adv.choose
    publishSelected b s m (openingPhase s) (challengeQueryImpl plainRoles (protocol s))
      (Strategy.mapOutput (fun _ _ => PUnit.unit) (adv.prover input state))
      (gameOpenings b s m V input)

/-- A completed compiled run retains the chooser cut separately from the interaction. -/
structure Trace (ambient : OracleSpec.{0, 0} ι) (q : ProtocolSpec)
    (O : Transcript q → Type) (X T : Type) where
  /-- The chosen public input. -/
  input : X
  /-- Queries before interaction. -/
  initial : QueryLog ambient
  /-- Compiled transcript, final prover output and verifier verdict. -/
  obs : Outcome plainRoles q O T
  /-- All prover segments including the last action. -/
  segments : ProverLogSegments ambient q

/-- The joint experiment used in both security reductions. -/
def traceRun : ProbComp (Trace ambient (protocol s) O (S × B.Data) T) :=
  (world.prod (.fresh _)).experiment do
    let ((input, state), log) ← (simulateQ QueryImpl.proverWithCoins adv.choose).withWorldQueryLog
    let (obs, seg, _) ← (verifier s V).runWithProverLogSegments input (adv.prover input state)
    return ⟨input, log, obs, seg⟩

/-- Read the log at a send, including the chooser exactly once. The fallback only concerns
indices beyond the sends of the transcript. -/
def Trace.cut {q : ProtocolSpec} {F : Transcript q → Type} (z : Trace ambient q F X T)
    (n : ℕ) : QueryLog ambient :=
  z.initial ++ if h : n < z.segments.messages.length then z.segments.cumulative ⟨n, h⟩
    else z.segments.concat

/-- Recover the source messages at the specified cuts. -/
def extractTranscript (e : Extractors s) (tr : Transcript (protocol s))
    (logs : ℕ → QueryLog ambient) :
    OracleTranscript p :=
  let ⟨v, cm, _⟩ := parse s (openingPhase s) tr
  rebuild s e v cm logs

/-- At some selected oracle node, the claimed answer disagrees with extraction at publication
or the final log changes the extracted message. -/
def ExtractionFailure : {p : OracleProtocolSpec} → (s : Schemes ambient p) → Budgets s →
    (OracleNode p → Prop) → (v : ViewTranscript p) → Commitments s v.path → Claims s v.path →
    (ℕ → QueryLog ambient) → QueryLog ambient → Prop
  | .pure _, _, _, _, _, _, _, _, _ => False
  | .liftBind (.message _) next, s, d, hit, ⟨x, v⟩, cm, c, logs, last =>
    ExtractionFailure (p := next x) (s x) (fun i => d ⟨x, i⟩) (fun i => hit ⟨x, i⟩) v cm c
      (fun n => logs (n+1)) last
  | .liftBind (.challenge _) next, s, d, hit, ⟨_, v⟩, cm, c, logs, last =>
    ExtractionFailure (p := next ()) s d hit v cm c logs last
  | .liftBind (.oracle _ I) next, s, d, hit, ⟨_, v⟩, cm, c, logs, last =>
    let extract := (d (.inl ())).ext.extract s.1.pp cm.1
    (hit (.inl ()) ∧ (c.1.2 ≠ I.batch.answer (extract (logs 0)) c.1.1 ∨
      extract (logs 0) ≠ extract last)) ∨
    ExtractionFailure (p := next ()) s.2 (fun i => d (.inr i)) (fun i => hit (.inr i))
      v cm.2 c.2 (fun n => logs (n+1)) last

/-- Only an accepting run can cause a loss in the reduction. -/
def AcceptedExtractionFailure (hit : OracleNode p → Prop)
    (z : Trace ambient (protocol s) O X T) : Prop :=
  let ⟨v, cm, c, _⟩ := parse s (openingPhase s) z.obs.1
  z.obs.2.2.isSome ∧ ExtractionFailure s d hit v cm c z.cut (z.initial ++ z.segments.concat)

end Interactive.BCS
