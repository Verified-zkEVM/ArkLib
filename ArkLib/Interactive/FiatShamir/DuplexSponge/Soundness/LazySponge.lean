/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.HybridGames
public import VCVio.OracleComp.Constructions.RandomPermutation.Conditioning

/-!
# The lazy ideal duplex-sponge oracle

The ideal oracle samples a random function and a random permutation once. `lazySpongeImpl`
answers the same queries lazily from a `SpongeTable`: a fresh hash query gets a uniform value, a
fresh forward query a uniform output that no recorded edge uses, and a fresh inverse query a
uniform input that no recorded edge uses. Repeated queries are answered from the table and
leave it unchanged.
The lazy oracle is a proof device. It is noncomputable because it samples the unused states with
`SampleableType.ofFintype`, which enumerates a finite type through `Fintype.equivFin`.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec OracleComp.PermutationConditioning

variable {StmtIn U : Type} [SpongeSize U]

/-- The permutation edges recorded by forward and inverse entries, newest first. -/
def SpongeTable.edges (table : SpongeTable StmtIn U) :
    List (CanonicalSpongeState U × CanonicalSpongeState U) :=
  table.filterMap SpongeTableEntry.edge?

/-- A uniform element of a finite nonempty type. -/
noncomputable def uniformElement (α : Type) [Fintype α] [Nonempty α] : ProbComp α :=
  letI := SampleableType.ofFintype α
  $ᵗ α

variable [DecidableEq StmtIn] [DecidableEq U] [Fintype U] [∀ n, SampleableType (Vector U n)]

/-- The lazy hash answer: cached, or a fresh uniform capacity segment. -/
def lazyHash (stmt : StmtIn) :
    StateT (SpongeTable StmtIn U) ProbComp (Vector U (SpongeSize.C U)) := do
  let table ← get
  match table.hashLookup stmt with
  | some value => pure value
  | none => do
      let value ← StateT.lift ($ᵗ (Vector U (SpongeSize.C U)))
      set (SpongeTableEntry.hash stmt value :: table)
      pure value

open scoped Classical in
/-- The lazy forward answer: cached, or a uniform output unused by the recorded edges. -/
noncomputable def lazyForward (input : CanonicalSpongeState U) :
    StateT (SpongeTable StmtIn U) ProbComp (CanonicalSpongeState U) := do
  let table ← get
  match table.forwardLookup input with
  | some output => pure output
  | none => do
      let output ← StateT.lift
        (if _ : Nonempty (UnusedOutputs table.edges) then
          Subtype.val <$> uniformElement (UnusedOutputs table.edges)
        else $ᵗ (CanonicalSpongeState U))
      set (SpongeTableEntry.forward input output :: table)
      pure output

open scoped Classical in
/-- The lazy inverse answer: cached, or a uniform input unused by the recorded edges. -/
noncomputable def lazyInverse (output : CanonicalSpongeState U) :
    StateT (SpongeTable StmtIn U) ProbComp (CanonicalSpongeState U) := do
  let table ← get
  match table.inverseLookup output with
  | some input => pure input
  | none => do
      let input ← StateT.lift
        (if _ : Nonempty (UnusedInputs table.edges) then
          Subtype.val <$> uniformElement (UnusedInputs table.edges)
        else $ᵗ (CanonicalSpongeState U))
      set (SpongeTableEntry.inverse input output :: table)
      pure input

/-- The lazy ideal duplex-sponge oracle. -/
noncomputable def lazySpongeImpl :
    QueryImpl (duplexSpongeOracle StmtIn U) (StateT (SpongeTable StmtIn U) ProbComp) where
  toFun
  | .inl stmt => lazyHash stmt
  | .inr (.inl input) => lazyForward input
  | .inr (.inr output) => lazyInverse output

end Interactive.DuplexSponge
