/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazySpongeEquiv
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazyDomination
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.WordIntertwining

/-!
# From the ideal world to the challenge-word game

The first hops of the soundness proof replace the ideal duplex-sponge world by a game in which the
challenge words are sampled lazily:

1. the ideal world has the output law of the lazy ideal sponge
   (`soundnessProgram_duplexSpongeFiatShamir_eq_lazy`);
2. the D2S simulator with fresh uniform blocks is dominated by the lazy sponge until a capacity
   collision, so the lazy game is bounded by the simulator game or a capacity collision in the
   final table (`prEvent_playGame_lazy_le_simulator`);
3. fresh blocks and blocks read from cached uniform challenge words give the same output and table
   (`playGame_freshBlock_eq_playWordGame`).

## Main statements

* `prEvent_playGame_lazy_le_playWordGame`: hops 2 and 3 for any program.
* `prEvent_soundnessProgram_le_playWordGame`: the three hops for the DSFS soundness program. The
  collision event of the word game is bounded by `prEvent_playWordGame_not_collisionFree_le`.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Section 5.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec} [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)]

section Program

variable [DecidableEq StmtIn] [DecidableEq U] [Fintype U]

/-- An output event of the game run with the lazy ideal sponge is bounded by the same event, or a
capacity collision in the final table, in the challenge-word game with uniform words. -/
theorem prEvent_playGame_lazy_le_playWordGame (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (P : α → Prop) :
    Pr{let z ← playGame world lazySpongeImpl [] program}[P z.1] ≤
      Pr{let z ← playWordGame (δ := δ) codec world (wordSampler codec) (liftPublic program)}[
        P z.1 ∨ ¬ z.2.1.table.CollisionFree] := by
  have hfresh := (playGame_freshBlock_eq_playWordGame (δ := δ) codec world program).prEvent_eq
    (fun w => P w.1 ∨ ¬ w.2.CollisionFree)
  simp only [prEvent_map] at hfresh
  exact (prEvent_playGame_lazy_le_simulator (δ := δ) codec world program P).trans
    (le_of_eq hfresh)

end Program

/-- **From the ideal world to the word game.** For every adversary, an event of the DSFS soundness
program in the ideal world `idealWorldWith world` is bounded by the same event, or a capacity
collision, in the challenge-word game run on the soundness core `dsfsSoundnessCore V codec adv`. -/
theorem prEvent_soundnessProgram_le_playWordGame [VCVCompatible StmtIn] [VCVCompatible U]
    {StmtOut : Type} (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← NARG.Verifier.soundnessProgram (Verifier.duplexSpongeFiatShamir V codec δ)
        (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle adv}[event z] ≤
      Pr{let z ← playWordGame (δ := δ) codec world (wordSampler codec)
          (liftPublic (dsfsSoundnessCore V codec adv))}[
        event z.1 ∨ ¬ z.2.1.table.CollisionFree] := by
  have hlazy := (soundnessProgram_duplexSpongeFiatShamir_eq_lazy V codec world adv).prEvent_eq
    event
  simp only [prEvent_map] at hlazy
  exact (le_of_eq hlazy).trans (prEvent_playGame_lazy_le_playWordGame codec world _ event)

end Interactive.DuplexSponge
