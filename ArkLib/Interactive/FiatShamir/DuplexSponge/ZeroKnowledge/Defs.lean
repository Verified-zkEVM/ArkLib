/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Simulator
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# Parameters of the duplex-sponge zero-knowledge games

The uniform salt `uniformSalt` and the predicate `publicPermutationQuery`, which selects the
public permutation queries that the zero-knowledge query bound counts. The zero-knowledge
statement, [CO25, Definition 7.4], is `Interactive.NARG.zeroKnowledgeWithSimulator` for the compiled
reduction and the simulator `zkSimulator`.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal NNReal

local instance (α : Type) : MeasurableSpace α := ⊤

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [FinEnum U] [Nonempty U]
  [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]

/-- The uniform salt required for the salt-guessing estimate. -/
def uniformSalt (δ : Nat) : ProbComp (Vector U δ) := by
  letI : SampleableType U := FinEnum.SampleableType _
  exact uniformSample _

omit [SpongeUnit U] [SpongeSize U] [DecidableEq U] in
/-- The chosen executable sampler has the uniform salt distribution. -/
theorem uniformSalt_evalDist (δ : Nat) :
    𝒟[uniformSalt (U := U) δ] = ProbabilityTheory.uniformOn Set.univ := by
  unfold uniformSalt
  exact SampleableType.evalDist_uniformSample

omit [SpongeUnit U] [SpongeSize U] [DecidableEq U] [FinEnum U] [Nonempty U] in
/-- The salt sample space has `|U|^δ` elements. -/
theorem uniformSalt_card (δ : Nat) :
    Fintype.card (Vector U δ) = Fintype.card U ^ δ := by
  rw [Fintype.card_congr Equiv.rootVectorEquivFin, Fintype.card_fun, Fintype.card_fin]

/-- Count both public permutation directions, excluding private coins, ambient queries and the
statement hash. -/
def publicPermutationQuery :
    (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false

end Interactive.DuplexSponge
