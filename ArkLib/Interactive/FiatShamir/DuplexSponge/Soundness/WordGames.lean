/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazySponge

/-!
# Challenge-word games

In the later hybrids the simulator programs squeezed blocks from a cached
*challenge-word oracle*: for a statement, salt and challenge node it returns a challenge and an
encoded word. The hybrid games run programs over the public interface extended by the word
oracle (`hybridSpec`, `liftPublic`); the word game `playWordGame` answers the word oracle from a
cache filled by a sampler. The first sampler, `wordSampler`, draws a uniform word and decodes
it.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-! ## Samplers -/

section Samplers

variable [Fintype U] [∀ n, SampleableType (Vector U n)]

/-- A uniform word, together with its decoding. -/
def wordSampler (codec : Codec protocol U) :
    QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp where
  toFun key := do
    let word ← $ᵗ (Vector U (codec.challengeSize key.2.2))
    pure (codec.decode key.2.2 word, word)

end Samplers

/-! ## The hybrid interface -/

/-- The public interface extended by the challenge-word oracle. -/
abbrev hybridSpec (ambient : OracleSpec ι) (StmtIn U : Type) [SpongeSize U] (δ : Nat)
    {protocol : ProtocolSpec} (codec : Codec protocol U) :=
  unifSpec + (ambient + (duplexSpongeOracle StmtIn U + challengeWordSpec StmtIn U δ codec))

/-- Embed a program over the public interface into the hybrid interface. -/
def liftPublic {codec : Codec protocol U} {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    OracleComp (hybridSpec ambient StmtIn U δ codec) α :=
  simulateQ (⟨fun
    | .inl n => query (spec := hybridSpec ambient StmtIn U δ codec) (.inl n)
    | .inr (.inl q) => query (spec := hybridSpec ambient StmtIn U δ codec) (.inr (.inl q))
    | .inr (.inr q) =>
        query (spec := hybridSpec ambient StmtIn U δ codec) (.inr (.inr (.inl q)))⟩ :
      QueryImpl _ _) program

/-! ## Hybrid handlers -/

variable [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- The simulator state of the word hybrids: the simulator table and the word cache. -/
abbrev WordState (StmtIn U : Type) [SpongeSize U] (δ : Nat) {protocol : ProtocolSpec}
    (codec : Codec protocol U) :=
  SimulatorState StmtIn U δ protocol × (challengeWordSpec StmtIn U δ codec).QueryCache

/-- The word hybrid: private coins, the ambient world, the simulator programmed from the cached
word oracle, and direct access to that oracle, all on one state. -/
noncomputable def wordGameImpl {α : Type} (codec : Codec protocol U)
    (ambientImpl : QueryImpl ambient (StateT α ProbComp))
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp) :
    QueryImpl (hybridSpec ambient StmtIn U δ codec)
      (StateT (α × WordState StmtIn U δ codec) ProbComp) where
  toFun
  | .inl n => StateT.lift (query (spec := unifSpec) n)
  | .inr (.inl q) => StateT.mk fun s => do
      let (answer, a) ← (ambientImpl q).run s.1
      pure (answer, (a, s.2))
  | .inr (.inr (.inl q)) => StateT.mk fun s => do
      let (answer, b) ← (simulatorWith codec
        (challengeWordSource codec sampler.withCaching) q).run s.2
      pure (answer, (s.1, b))
  | .inr (.inr (.inr key)) => StateT.mk fun s => do
      let (answer, cache) ← (sampler.withCaching key).run s.2.2
      pure (answer, (s.1, (s.2.1, cache)))

/-- Run a hybrid program with a fresh ambient world and empty simulator state and cache,
returning the output and the final simulator state. -/
noncomputable def playWordGame {α : Type} (codec : Codec protocol U)
    (ambientWorld : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (program : OracleComp (hybridSpec ambient StmtIn U δ codec) α) :
    ProbComp (α × WordState StmtIn U δ codec) := do
  let a ← ambientWorld.init
  let (out, s) ← (simulateQ (wordGameImpl codec ambientWorld.impl sampler) program).run
    (a, ({}, ∅))
  pure (out, s.2)

end Interactive.DuplexSponge
