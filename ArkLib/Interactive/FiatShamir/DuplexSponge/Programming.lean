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

To simulate arbitrary protocol schedules without padding between consecutive verifier
challenges, the simulator carries an open partial rate buffer `SpongeBuffer`: it buffers
committed challenge units strictly shorter than one rate block `R`, emits a forward edge
whenever a full block accumulates, skips flushing on empty prover messages, and flushes with
uniform padding only before a nonempty prover message or at termination.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec

/-- The finite forward edges supplied by a duplex-sponge simulator. -/
abbrev PermutationProgram (U : Type) [SpongeUnit U] [SpongeSize U] :=
  List (CanonicalSpongeState U × CanonicalSpongeState U)

/-- Install a forward-edge program while retaining the sampled hash function.
Under `PermutationConditioning.FreshProgram trace program`, installing the program in a uniform
extension of `trace` gives a uniform extension of `trace ++ program`. The sources are distinct
and fresh among exposed inputs. The targets are distinct and fresh among exposed outputs. -/
def programmedRealization {StmtIn U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
    (realization : DuplexSpongeOracleFamily StmtIn U) (program : PermutationProgram U) :
    DuplexSpongeOracleFamily StmtIn U :=
  (realization.1, PermutationConditioning.install realization.2 program)

/-- Open partial rate buffer carried by the duplex-sponge zero-knowledge simulator.

* `closed sponge`: no unemitted challenge units are buffered; after initialization and nonempty
  absorptions, `sponge.squeezePos = Fin.last (SpongeSize.R U)`.
* `openBuf pendingIn buf hpos hlt`: `buf` holds `0 < buf.length < R` committed challenge units
  awaiting the remaining units of the rate block whose forward edge starts at `pendingIn`.
  Because every positive squeeze resets `absorbPos := 0` and empty absorptions are no-ops,
  `absorbPos` is implicitly `0`. -/
inductive SpongeBuffer (U : Type) [SpongeUnit U] [SpongeSize U] where
  | closed (sponge : CanonicalDuplexSponge U)
  | openBuf (pendingIn : CanonicalSpongeState U) (buf : List U)
      (hpos : 0 < buf.length) (hlt : buf.length < SpongeSize.R U)

/-- Package a leftover list shorter than one rate block into a `SpongeBuffer`. -/
def mkSpongeBuffer {U : Type} [SpongeUnit U] [SpongeSize U]
    (state : CanonicalSpongeState U) (rem : List U) (hlt : rem.length < SpongeSize.R U) :
    SpongeBuffer U :=
  if hpos : 0 < rem.length then
    .openBuf state rem hpos hlt
  else
    .closed { state := state, absorbPos := 0, squeezePos := Fin.last (SpongeSize.R U) }

/-- Build a canonical sponge state from a list of `R` rate units and a `C`-unit capacity. -/
def stateFromRateList {U : Type} [SpongeSize U] (rateList : List U)
    (hrate : rateList.length = SpongeSize.R U) (cap : Vector U (SpongeSize.C U)) :
    CanonicalSpongeState U :=
  ((⟨rateList.toArray, by simpa using hrate⟩ : Vector U (SpongeSize.R U)) ++ cap).cast
    (SpongeSize.R_plus_C_eq_N U)

/-- Sample independent uniform capacities for every complete `R`-unit block in `units`, emitting
one forward edge per full block from `pendingIn` and leaving any partial suffix (`< R` units) in
the returned `SpongeBuffer`. -/
def pushFullBlocks {U : Type} [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]
    (pendingIn : CanonicalSpongeState U) (units : List U) :
    ProbComp (SpongeBuffer U × PermutationProgram U) :=
  if hfull : SpongeSize.R U ≤ units.length then do
    let _ : SampleableType U := FinEnum.SampleableType U
    let cap ← SampleableType.vector U (SpongeSize.C U)
    let headList := units.take (SpongeSize.R U)
    have hhead : headList.length = SpongeSize.R U := by
      simp [headList, Nat.min_eq_left hfull]
    let nextState := stateFromRateList headList hhead cap
    let (buf', restProg) ← pushFullBlocks nextState (units.drop (SpongeSize.R U))
    pure (buf', (pendingIn, nextState) :: restProg)
  else
    pure (mkSpongeBuffer pendingIn units (Nat.lt_of_not_ge hfull), [])
termination_by units.length
decreasing_by
  simp only [List.length_drop]
  have := SpongeSize.R_pos U
  omega

/-- Append committed challenge units to `buf`, emitting forward edges for each completed rate
block. Empty input is a complete no-op and preserves `buf` (including `absorbPos` when closed). -/
def pushBuffer {U : Type} [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]
    (buf : SpongeBuffer U) (units : List U) :
    ProbComp (SpongeBuffer U × PermutationProgram U) :=
  match units with
  | [] => pure (buf, [])
  | u :: us =>
    match buf with
    | .closed sponge => pushFullBlocks sponge.state (u :: us)
    | .openBuf pendingIn rem _ _ => pushFullBlocks pendingIn (rem ++ u :: us)

/-- Flush any open partial rate buffer by sampling uniform padding and capacity, emitting its
pending forward edge, and returning a closed sponge with `squeezePos = Fin.last R`. -/
def flushBuffer {U : Type} [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]
    (buf : SpongeBuffer U) : ProbComp (CanonicalDuplexSponge U × PermutationProgram U) :=
  match buf with
  | .closed sponge => pure (sponge, [])
  | .openBuf pendingIn rem _ hlt => do
    let _ : SampleableType U := FinEnum.SampleableType U
    let pad ← SampleableType.vector U (SpongeSize.R U - rem.length)
    let cap ← SampleableType.vector U (SpongeSize.C U)
    let rateList := rem ++ pad.toList
    have hrate : rateList.length = SpongeSize.R U := by
      simp [rateList, Nat.add_sub_of_le hlt.le]
    let nextState := stateFromRateList rateList hrate cap
    pure ({ state := nextState, absorbPos := 0, squeezePos := Fin.last (SpongeSize.R U) },
      [(pendingIn, nextState)])

/-- The public hash and permutation oracle in the NARG zero-knowledge game.
`DuplexSpongeOracleFamily.sample` uses a noncomputable uniform sampler over permutations of the
whole sponge state space. The simulator `zkSimulator` is executable. Installation uses swaps
and preserves exposed answers under `PermutationConditioning.FreshProgram`. -/
noncomputable def idealWorld (StmtIn U : Type) [SpongeUnit U] [SpongeSize U]
    [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U] :
    ProgrammableOracle (duplexSpongeOracle StmtIn U) where
  toStatefulOracle := randomSpongeOracle StmtIn U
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
