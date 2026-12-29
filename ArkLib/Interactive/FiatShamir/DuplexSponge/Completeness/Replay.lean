/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Compiler

/-!
# Replay of duplex-sponge Fiat–Shamir

At a fixed sponge realization, the verifier reconstructs the honest prover's transcript from
the path of the proof.

## Main definitions

* `fixedChallenge`: replay a node prefix to obtain the next verifier message.
* `fixedChallengeWorld` and `fixedSpongeWorld`: add the fixed answers to an ambient world.
* `runProverTranscript`: run the prover under fixed sponge answers and retain its transcript
  alongside its terminal output.

## Main results

* `simulateQ_runProverSponge_eq_map`: the compiled prover returns the path and terminal
  output of the transcript run.
* `completeSponge_eq_of_mem_support_runProverTranscript`: replaying a path from the
  honest transcript recovers the verifier messages.
* `simulateQ_runOutcome_fixedChallenge`: the source reduction with these verifier messages
  runs the source verifier on the same transcript.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
  [SpongeUnit U] [SpongeSize U]

/-- The deterministic verifier message at a node. Replay the absorbs and squeezes along its
prefix, then decode the squeeze at the node. -/
def fixedChallenge
    (p : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) Id) :
    (protocol : ProtocolSpec) → Codec protocol U → CanonicalDuplexSponge U →
      (q : ChallengeNode plainRoles protocol) → challengeSpec plainRoles protocol q
  | .pure _, _, _, ⟨q, _⟩ => q.elim
  | .liftBind (.message _) _, _, _, ⟨.inl _, h⟩ => nomatch h
  | .liftBind (.message X) rest, codec, sponge, ⟨.inr ⟨message, q⟩, h⟩ =>
    let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
    let next := evalWithAnswerFn p (sponge.absorb (codec.encode root message).toList)
    fixedChallenge p (rest message) (codec.child message) next ⟨q, h⟩
  | .liftBind (.challenge C) rest, codec, sponge, ⟨.inl u, h⟩ =>
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl u, h⟩
    codec.decode root (evalWithAnswerFn p (sponge.squeeze (codec.challengeSize root))).1
  | .liftBind (.challenge C) rest, codec, sponge, ⟨.inr ⟨⟨⟩, q⟩, h⟩ =>
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let next := (evalWithAnswerFn p (sponge.squeeze (codec.challengeSize root))).2
    fixedChallenge p (rest ()) (codec.child ()) next ⟨q, h⟩

/-- The sponge after hashing the statement and absorbing the fixed salt. -/
def fixedSpongeStart (f : DuplexSpongeOracleFamily StmtIn U) (stmt : StmtIn)
    {δ : Nat} (salt : Vector U δ) : CanonicalDuplexSponge U :=
  let start : CanonicalDuplexSponge U := evalWithAnswerFn f.1 (_root_.DuplexSponge.start stmt)
  let p : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) Id := ⟨fun x => f.2 x⟩
  evalWithAnswerFn p (start.absorb salt.toList)

/-- Route a compiled argument's sponge queries to fixed answers and its ambient queries to
the ambient oracle. -/
def fixedSpongeRouting (f : DuplexSpongeOracleFamily StmtIn U) :
    QueryImpl (ambient + duplexSpongeOracle StmtIn U) (OracleComp ambient) :=
  (QueryImpl.id' ambient).addLift
    (⟨fun q => pure (f.realizationAnswer q)⟩ :
      QueryImpl (duplexSpongeOracle StmtIn U) (OracleComp ambient))

/-- The compiled-world oracle for a fixed hash and permutation, retaining the ambient state. -/
def fixedSpongeWorld (world : StatefulOracle unifSpec ambient)
    (f : DuplexSpongeOracleFamily StmtIn U) :
    StatefulOracle unifSpec (ambient + duplexSpongeOracle StmtIn U) :=
  world.route (fixedSpongeRouting f)

/-- Route source verifier messages to the fixed sponge and leave ambient queries unchanged. -/
def fixedChallengeRouting
    (f : DuplexSpongeOracleFamily StmtIn U) (codec : Codec protocol U) (stmt : StmtIn)
    {δ : Nat} (salt : Vector U δ) :
    QueryImpl (ambient + challengeSpec plainRoles protocol) (OracleComp ambient) :=
  let draw : QueryImpl (challengeSpec plainRoles protocol) (OracleComp ambient) :=
    ⟨fun q => pure
      (fixedChallenge ⟨fun x => f.2 x⟩ protocol codec (fixedSpongeStart f stmt salt) q)⟩
  (QueryImpl.id' ambient).addLift draw

/-- The source-world oracle when its verifier messages come from a fixed sponge and salt.
The ambient queries retain the ambient world's state. -/
def fixedChallengeWorld (world : StatefulOracle unifSpec ambient)
    (f : DuplexSpongeOracleFamily StmtIn U) (codec : Codec protocol U) (stmt : StmtIn)
    {δ : Nat} (salt : Vector U δ) :
    StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol) :=
  world.route (fixedChallengeRouting f codec stmt salt)

end Interactive.DuplexSponge

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι StmtIn U Out : Type} {ambient : OracleSpec ι} [SpongeSize U]
variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- Handle source queries with `impl` and answer each public sponge query from `sponge`. -/
def fixedSpongeImpl (impl : QueryImpl (unifSpec + ambient) m)
    (sponge : QueryImpl (duplexSpongeOracle StmtIn U) Id) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) m where
  toFun
    | .inl q => impl (.inl q)
    | .inr (.inl q) => impl (.inr q)
    | .inr (.inr q) => pure (sponge q)

/-- Restrict fixed sponge answers to the forward permutation. -/
def fixedForwardImpl (sponge : QueryImpl (duplexSpongeOracle StmtIn U) Id) :
    QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) Id :=
  ⟨fun q => sponge (.inr (.inl q))⟩

@[simp] theorem simulateQ_fixedSpongeImpl_liftAmbient {α : Type}
    (impl : QueryImpl (unifSpec + ambient) m)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) (p : OracleComp (unifSpec + ambient) α) :
    simulateQ (fixedSpongeImpl impl f) (liftAmbient p) = simulateQ impl p := by
  unfold liftAmbient
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q)
  · exact simulateQ_spec_query (fixedSpongeImpl impl f) (.inl q)
  · exact simulateQ_spec_query (fixedSpongeImpl impl f) (.inr (.inl q))

@[simp] theorem simulateQ_fixedSpongeImpl_liftForwardPermutation {α : Type}
    (impl : QueryImpl (unifSpec + ambient) m)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id)
    (p : OracleComp (forwardPermutationOracle (CanonicalSpongeState U)) α) :
    simulateQ (fixedSpongeImpl impl f)
      (liftForwardPermutation p) = pure (evalWithAnswerFn (fixedForwardImpl f) p) := by
  rw [← simulateQ_pure_eq_evalWithAnswerFn]
  unfold liftForwardPermutation
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  exact simulateQ_spec_query (fixedSpongeImpl impl f) (.inr (.inr (.inr (.inl q))))

variable [SpongeUnit U]

/-- Record the complete transcript of the compiled prover with fixed forward permutation
answers, leaving all source queries in the oracle computation. -/
def runProverTranscript (forward : QueryImpl (forwardPermutationOracle
    (CanonicalSpongeState U)) Id) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (sponge : CanonicalDuplexSponge U) →
    OracleComp (unifSpec + ambient) (Interactive.Transcript protocol × Out)
  | .pure _, _, prover, _ => do
    let out ← prover
    pure (⟨⟩, out)
  | .liftBind (.message X) rest, codec, prover, sponge => do
    let ⟨message, nextProver⟩ ← prover
    let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
    let next := evalWithAnswerFn forward (sponge.absorb (codec.encode root message).toList)
    let (tr, out) ←
      runProverTranscript forward (rest message) (codec.child message) nextProver next
    pure (⟨message, tr⟩, out)
  | .liftBind (.challenge C) rest, codec, prover, sponge => do
    let continuations ← prover
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let (encoded, next) := evalWithAnswerFn forward (sponge.squeeze (codec.challengeSize root))
    let message := codec.decode root encoded
    let (tr, out) ← runProverTranscript forward (rest ()) (codec.child ()) (continuations message)
      next
    pure (⟨message, tr⟩, out)

/-- At fixed sponge answers, the compiled prover returns the path of its transcript and the
same terminal output. -/
theorem simulateQ_runProverSponge_eq_map
    (impl : QueryImpl (unifSpec + ambient) m)
    (f : QueryImpl (duplexSpongeOracle StmtIn U) Id) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (sponge : CanonicalDuplexSponge U) →
    simulateQ (fixedSpongeImpl impl f) (runProverSponge protocol codec prover sponge) =
      (fun obs => (obs.1.path, obs.2)) <$>
        simulateQ impl (runProverTranscript (fixedForwardImpl f) protocol codec prover sponge)
  | .pure _, _, prover, _ => by
    simp [runProverSponge, runProverTranscript, simulateQ_bind, simulateQ_pure,
      map_eq_bind_pure_comp, bind_assoc]
  | .liftBind (.message X) rest, codec, prover, sponge => by
    simp only [runProverSponge, runProverTranscript, simulateQ_bind,
      simulateQ_fixedSpongeImpl_liftAmbient, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun ⟨msg, nextProver⟩ => ?_
    simp only [simulateQ_bind, simulateQ_pure,
      simulateQ_fixedSpongeImpl_liftForwardPermutation, LawfulMonad.pure_bind]
    erw [simulateQ_runProverSponge_eq_map impl f]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, LawfulMonad.pure_bind]
    rfl
  | .liftBind (.challenge C) rest, codec, prover, sponge => by
    simp only [runProverSponge, runProverTranscript, simulateQ_bind,
      simulateQ_fixedSpongeImpl_liftAmbient, simulateQ_fixedSpongeImpl_liftForwardPermutation,
      simulateQ_pure, LawfulMonad.pure_bind, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun continuations => ?_
    erw [simulateQ_runProverSponge_eq_map impl f]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, LawfulMonad.pure_bind]
    rfl

/-- Completing a proof path at the same forward permutation reproduces every verifier
message in the honest transcript. Source queries may choose any response in their support. -/
theorem completeSponge_eq_of_mem_support_runProverTranscript
    (forward : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) Id) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (sponge : CanonicalDuplexSponge U) →
    {obs : Interactive.Transcript protocol × Out} →
    obs ∈ support (runProverTranscript forward protocol codec prover sponge) →
    (evalWithAnswerFn forward (completeSponge protocol codec obs.1.path sponge)).1.val = obs.1
  | .pure _, _, _, _, ⟨⟨⟩, _⟩, _ => rfl
  | .liftBind (.message X) rest, codec, prover, sponge, obs, h => by
    simp only [runProverTranscript, mem_support_bind_iff] at h
    obtain ⟨⟨msg, nextProver⟩, _, h⟩ := h
    simp only [mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨⟨tr, out⟩, htr, rfl⟩ := h
    change (evalWithAnswerFn forward
      (completeSponge (.liftBind (.message X) rest) codec ⟨msg, tr.path⟩ sponge)).1.val =
      ⟨msg, tr⟩
    rw [completeSponge, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact congrArg (fun tail : Interactive.Transcript (rest msg) =>
      (⟨msg, tail⟩ : Interactive.Transcript (.liftBind (.message X) rest)))
      (completeSponge_eq_of_mem_support_runProverTranscript
      forward (rest msg) (codec.child msg) nextProver _ htr)
  | .liftBind (.challenge C) rest, codec, prover, sponge, obs, h => by
    simp only [runProverTranscript, mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨continuations, _, ⟨⟨tr, out⟩, htr, rfl⟩⟩ := h
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let result := evalWithAnswerFn forward (sponge.squeeze (codec.challengeSize root))
    let msg := codec.decode root result.1
    change (evalWithAnswerFn forward
      (completeSponge (.liftBind (.challenge C) rest) codec ⟨⟨⟩, tr.path⟩ sponge)).1.val =
      ⟨msg, tr⟩
    rw [completeSponge, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact congrArg (fun tail : Interactive.Transcript (rest ()) =>
      (⟨msg, tail⟩ : Interactive.Transcript (.liftBind (.challenge C) rest)))
      (completeSponge_eq_of_mem_support_runProverTranscript forward (rest ()) (codec.child ())
        (continuations msg) result.2 htr)

private theorem run_fixedChallenge_bind {α : Type}
    (forward : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) Id) :
    (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (sponge : CanonicalDuplexSponge U) →
    (g : Interactive.Transcript protocol × Out → OracleComp (unifSpec + ambient) α) →
    (Interaction.TwoParty.Lens.run protocol prover
      (sampler plainRoles protocol (fun q => pure (fixedChallenge forward protocol codec sponge q)))
      >>= fun obs => g (obs.1, obs.2.1)) =
      (runProverTranscript forward protocol codec prover sponge >>= g)
  | .pure u, _, prover, _, g => by
    cases u
    rw [Interaction.TwoParty.Lens.run_pure]
    simp [runProverTranscript, sampler, PureEnd.toStrategy, PureEnd.mapOutput, samplerEnd,
      map_eq_bind_pure_comp, bind_assoc]
  | .liftBind (.message X) rest, codec, prover, sponge, g => by
    erw [run_sampler_sender (roles := plainRoles) rfl]
    rw [runProverTranscript, bind_assoc]
    refine bind_congr fun ⟨msg, nextProver⟩ => ?_
    rw [bind_assoc]
    exact run_fixedChallenge_bind forward (rest msg) (codec.child msg) nextProver _
      (fun obs => g (⟨msg, obs.1⟩, obs.2))
  | .liftBind (.challenge C) rest, codec, prover, sponge, g => by
    erw [run_sampler_receiver (roles := plainRoles) rfl]
    rw [runProverTranscript, bind_assoc]
    refine bind_congr fun continuations => ?_
    rw [LawfulMonad.pure_bind, bind_assoc]
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let result := evalWithAnswerFn forward (sponge.squeeze (codec.challengeSize root))
    let msg := codec.decode root result.1
    exact run_fixedChallenge_bind forward (rest ()) (codec.child ()) (continuations msg)
      result.2 (fun obs => g (⟨msg, obs.1⟩, obs.2))

/-- With fixed forward answers, the transcript runner is the source prover's run with the
deterministic verifier-message sampler derived from the sponge. -/
theorem runProverTranscript_eq_run_fixedChallenge
    (forward : QueryImpl (forwardPermutationOracle (CanonicalSpongeState U)) Id)
    (protocol : ProtocolSpec) (codec : Codec protocol U)
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out))
    (sponge : CanonicalDuplexSponge U) :
    runProverTranscript forward protocol codec prover sponge =
      (fun obs => (obs.1, obs.2.1)) <$>
        Interaction.TwoParty.Lens.run protocol prover
          (sampler plainRoles protocol
            (fun q => pure (fixedChallenge forward protocol codec sponge q))) := by
  rw [map_eq_bind_pure_comp]
  calc
    _ = runProverTranscript forward protocol codec prover sponge >>= pure :=
      (_root_.bind_pure _).symm
    _ = _ := (run_fixedChallenge_bind forward protocol codec prover sponge pure).symm

/-- Interpreting the source verifier messages with a fixed sponge gives the replay transcript,
followed by the source verifier in the same ambient computation. -/
theorem simulateQ_runOutcome_fixedChallenge {protocol : ProtocolSpec} {WitIn StmtOut WitOut : Type}
    {δ : Nat} (f : DuplexSpongeOracleFamily StmtIn U) (codec : Codec protocol U)
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (stmt : StmtIn) (wit : WitIn) (salt : Vector U δ) :
    let forward := fixedForwardImpl ⟨f.realizationAnswer⟩
    let sponge := fixedSpongeStart f stmt salt
    simulateQ ((QueryImpl.id' unifSpec).addLift (fixedChallengeRouting f codec stmt salt))
        (R.runOutcome stmt wit) = (do
      let (tr, out) ← runProverTranscript forward protocol codec (R.prover stmt wit) sponge
      let verdict ← liftComp (R.verifier.verify stmt tr).run (unifSpec + ambient)
      pure ⟨tr, out, verdict⟩) := by
  dsimp only
  let route : QueryImpl (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (OracleComp (unifSpec + ambient)) :=
    (QueryImpl.id' unifSpec).addLift (fixedChallengeRouting f codec stmt salt)
  change simulateQ route (R.runOutcome stmt wit) = _
  simp only [Reduction.runOutcome, Verifier.runWithCoins, simulateQ_bind,
    simulateQ_run_simulate_sampler, Verifier.liftWorld_self, simulateQ_pure]
  rw [runProverTranscript_eq_run_fixedChallenge, bind_map_left]
  congr 1
  · congr 1
    · have h : (⟨fun q => simulateQ route (QueryImpl.proverWithCoins q)⟩ :
          QueryImpl (unifSpec + ambient) (OracleComp (unifSpec + ambient))) =
          QueryImpl.id' (unifSpec + ambient) := by
        ext q
        rcases q with q | q
        · exact simulateQ_spec_query route (.inl q)
        · exact simulateQ_spec_query route (.inr (.inl q))
      rw [h, Generic.ProverStrategy.simulate_id']
  · funext obs
    obtain ⟨tr, out, _⟩ := obs
    congr 1
    rw [liftComp_def]
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    intro q
    exact simulateQ_spec_query route (.inr (.inl q))

end Interactive.DuplexSponge
