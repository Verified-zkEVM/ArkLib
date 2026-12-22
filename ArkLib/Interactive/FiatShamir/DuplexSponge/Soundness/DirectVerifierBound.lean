/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.WordGameBound
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.VerifierCoupling

/-!
# From the ideal world to the direct verifier

For a static codec whose challenges are rate-aligned (`StaticCodec.ChallengesAligned`), the DSFS
soundness program in the ideal world is bounded by two games with uniform challenge words: a
capacity collision in the word game, and the same event in the word game in which the verifier
reads its challenges from the word cache instead of evaluating the sponge.

This composes `prEvent_soundnessProgram_le_playWordGame` (lazy sponge, D2S simulator with fresh
blocks, word cache) with `prEvent_wordGame_le_direct_of_aligned` (honest-parse injectivity and the
coupling of the sponge and word views).
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U] {δ : Nat}
  [VCVCompatible StmtIn] [VCVCompatible U] [∀ n, SampleableType (Vector U n)]

/-- **From the ideal world to the direct verifier.** For a codec with rate-aligned challenges,
an event of the DSFS soundness program in the ideal world `idealWorldWith world` is bounded by a
capacity collision in the challenge-word game on the soundness core, plus the same event in the
word game with the direct verifier `wordDirectProgram`, both with uniform words. -/
theorem Codec.prEvent_soundnessProgram_le_wordDirect {StmtOut : Type} {protocol : ProtocolSpec}
    [DecidableEq (ChallengeNode plainRoles protocol)] (codec : Codec protocol U)
    (haligned : codec.ChallengesAligned) (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← NARG.Verifier.soundnessProgram
        (Verifier.duplexSpongeFiatShamir V codec δ)
        (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle adv}[event z] ≤
      Pr{let z ← playWordGame (δ := δ) codec world (wordSampler codec)
          (liftPublic (dsfsSoundnessCore V codec adv))}[¬ z.2.1.table.CollisionFree] +
      Pr{let z ← playWordGame (δ := δ) codec world (wordSampler codec)
          (wordDirectProgram V codec adv)}[event z.1] :=
  (prEvent_soundnessProgram_le_playWordGame V _ world adv event).trans
    (Codec.prEvent_wordGame_le_direct_of_aligned codec haligned world (wordSampler _)
      (wordSampler_decodes _) V adv event)

/-- Static wrapper forwarding to `Codec.prEvent_soundnessProgram_le_wordDirect`. -/
theorem prEvent_soundnessProgram_le_wordDirect {StmtOut : Type} (schedule : StaticProtocol)
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)] (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned) (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← NARG.Verifier.soundnessProgram
        (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
        (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle adv}[event z] ≤
      Pr{let z ← playWordGame (δ := δ) (StaticCodec.toCodec schedule sc) world
          (wordSampler (StaticCodec.toCodec schedule sc))
          (liftPublic (dsfsSoundnessCore V (StaticCodec.toCodec schedule sc) adv))}[
        ¬ z.2.1.table.CollisionFree] +
      Pr{let z ← playWordGame (δ := δ) (StaticCodec.toCodec schedule sc) world
          (wordSampler (StaticCodec.toCodec schedule sc))
          (wordDirectProgram V (StaticCodec.toCodec schedule sc) adv)}[event z.1] :=
  Codec.prEvent_soundnessProgram_le_wordDirect (StaticCodec.toCodec schedule sc)
    (StaticCodec.toCodec_challengesAligned haligned) world V adv event

end Interactive.DuplexSponge
