/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Compiler
public import ArkLib.Interactive.NonInteractive.ZeroKnowledge
public import VCVio.OracleComp.Constructions.RandomPermutation.Conditioning

/-!
# Programmable duplex-sponge world

The ideal world samples one hash function and one permutation. Installing a finite list of
forward edges changes the permutation by swaps; inverse answers are then derived from the
updated permutation. The world is the one used by adaptive NARG zero-knowledge games.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec

/-- The finite forward edges supplied by a duplex-sponge simulator. -/
abbrev PermutationProgram (U : Type) [SpongeUnit U] [SpongeSize U] :=
  List (CanonicalSpongeState U × CanonicalSpongeState U)

/-- Install a forward-edge program while retaining the sampled hash function.
Preserving prior exposed answers and the uniform extension law requires
`PermutationConditioning.FreshProgram trace program`: the programmed edges must have
distinct sources not occurring in the exposed trace and distinct targets not occurring
in the exposed trace. -/
def programmedRealization {StmtIn U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
    (realization : DuplexSpongeOracleFamily StmtIn U) (program : PermutationProgram U) :
    DuplexSpongeOracleFamily StmtIn U :=
  (realization.1, PermutationConditioning.install realization.2 program)

/-- The sponge cursor after a positive-length programmed squeeze. -/
def squeezePosAfterPositive {U : Type} [SpongeSize U] (len : Nat) (_hlen : 0 < len) :
    Fin (SpongeSize.R U + 1) :=
  ⟨(len - 1) % SpongeSize.R U + 1, by
    have hmod := Nat.mod_lt (len - 1) (SpongeSize.R_pos U)
    omega⟩

/-- One programmed challenge consists of its final sponge state and forward edges. -/
structure ProgramBlocksOutput (U : Type) [SpongeUnit U] [SpongeSize U] where
  sponge : CanonicalDuplexSponge U
  program : PermutationProgram U

/-- Finish a programmed squeeze from the chronological list of full permutation replies. -/
def finishProgram {U : Type} [SpongeUnit U] [SpongeSize U] (sponge : CanonicalDuplexSponge U)
    (len : Nat) (states : List (CanonicalSpongeState U)) : ProgramBlocksOutput U where
  sponge := if hlen : len = 0 then sponge else
    { state := states.getLastD sponge.state
      absorbPos := 0
      squeezePos := squeezePosAfterPositive len (Nat.pos_of_ne_zero hlen) }
  program := List.zip (sponge.state :: states) states

/-- Construct the permutation edges after rate blocks and capacity segments have been sampled. -/
def programBlocksFromSamples {U : Type} [SpongeUnit U] [SpongeSize U] {m len : Nat}
    (sponge : CanonicalDuplexSponge U)
    (rateBlocks : Vector (Vector U (SpongeSize.R U)) m)
    (capacities : Vector (Vector U (SpongeSize.C U)) m) : ProgramBlocksOutput U :=
  let states : Vector (CanonicalSpongeState U) m :=
    Vector.ofFn fun j =>
      (Vector.append (rateBlocks.get j) (capacities.get j)).cast
        (by simp [SpongeSize.R_plus_C_eq_N])
  finishProgram sponge len states.toList

/-- Sample rate blocks for a programmed challenge, padding only the final partial block. -/
def rateBlocksFromUnits {U : Type} [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U] :
    (m : Nat) → List U →
      ProbComp {blocks : List (Vector U (SpongeSize.R U)) // blocks.length = m}
  | 0, _ => pure ⟨[], rfl⟩
  | m + 1, units => do
      let headUnits := units.take (SpongeSize.R U)
      let restUnits := units.drop (SpongeSize.R U)
      let block ←
        if hFull : headUnits.length = SpongeSize.R U then
          pure <| Vector.ofFn fun j => headUnits.get ⟨j.1, by rw [hFull]; exact j.2⟩
        else do
          let padLen := SpongeSize.R U - headUnits.length
          let _ : SampleableType U := FinEnum.SampleableType U
          let pad ← SampleableType.vector U padLen
          let blockList := headUnits ++ pad.toList
          have hTake : headUnits.length ≤ SpongeSize.R U :=
            List.length_take_le (SpongeSize.R U) units
          have hLen : blockList.length = SpongeSize.R U := by
            simp [blockList, padLen, Nat.add_sub_of_le hTake]
          pure <| Vector.ofFn fun j => blockList.get ⟨j.1, by rw [hLen]; exact j.2⟩
      let ⟨tail, hTail⟩ ← rateBlocksFromUnits m restUnits
      pure ⟨block :: tail, by simp [hTail]⟩

/-- Executable block programming with independent uniform capacity segments.

Precondition: `sponge.squeezePos = Fin.last (SpongeSize.R U) ∨ len = 0`, i.e., every positive
squeeze starts at an exhausted squeeze cursor so each chunk begins with a fresh permutation call
and the final partial block can be padded uniformly. Otherwise the programmed edges mismatch the
sponge's remaining buffered rate units. -/
def programBlocks {U : Type} [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]
    (len : Nat) (sponge : CanonicalDuplexSponge U) (encoded : Vector U len) :
    ProbComp (ProgramBlocksOutput U) := do
  let m := Nat.ceil ((len : ℚ) / SpongeSize.R U)
  let ⟨blocks, hBlocks⟩ ← rateBlocksFromUnits m encoded.toList
  let rateBlocks : Vector (Vector U (SpongeSize.R U)) m :=
    ⟨blocks.toArray, by simpa using hBlocks⟩
  let _ : SampleableType U := FinEnum.SampleableType U
  let capacities ← SampleableType.vector (Vector U (SpongeSize.C U)) m
  pure (programBlocksFromSamples (len := len) sponge rateBlocks capacities)

/-- The public hash/permutation oracle in the NARG zero-knowledge game. Noncomputable:
`DuplexSpongeOracleFamily.sample` draws a uniform permutation of the whole sponge state space, for
which there is no executable sampler. The simulator `zkSimulator` itself is executable.
`install program realization` mutates the permutation by swaps and preserves exposed trace
distribution only under `PermutationConditioning.FreshProgram`. -/
noncomputable def idealWorld (StmtIn U : Type) [SpongeUnit U] [SpongeSize U]
    [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U] :
    ProgrammableOracle (duplexSpongeOracle StmtIn U) where
  toStatefulOracle := {
    State := DuplexSpongeOracleFamily StmtIn U
    init := DuplexSpongeOracleFamily.sample StmtIn U
    impl := DuplexSpongeOracleFamily.answer
  }
  Program := PermutationProgram U
  install program realization := some (programmedRealization realization program)

/-- Carry an ambient world through the simulator game without modifying it during programming. -/
def ambientWorld {ι : Type} {ambient : OracleSpec ι}
    (world : StatefulOracle unifSpec ambient) : ProgrammableOracle ambient where
  toStatefulOracle := world
  Program := Unit
  install _ state := some state

/-- The game combines the source ambient world with the ideal duplex-sponge world. Noncomputable
through `idealWorld`. -/
noncomputable def idealWorldWith {ι StmtIn U : Type} {ambient : OracleSpec ι}
    [SpongeUnit U] [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
    (world : StatefulOracle unifSpec ambient) :
    ProgrammableOracle (ambient + duplexSpongeOracle StmtIn U) :=
  (ambientWorld world).prod (idealWorld StmtIn U)

end Interactive.DuplexSponge
