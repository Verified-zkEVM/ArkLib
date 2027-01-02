/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.Correctness

/-!
# Nonrecursive Hachi at a concrete lift commitment

`hachiCommitment` (`Correctness.lean`) is generic in the lift commitment `K`, whose commitment
space `K.TCom` is opaque. Correctness holds for every such commitment, but an implementation needs
a concrete one. This file instantiates the commitment at `hachiLiftCom`
(`RingSwitch/LiftRelations.lean`), the Ajtai product `D · (z ‖ ρ)` [NOZ26], which commits to the
quotient as digits ([NOZ26], §4.3).

## Main definitions

* `nonrecursiveLiftCom`: `hachiLiftCom` at the chain's shortness parameters `bound = P.γ` and
  digit base `P.bZero`.
* `hachiCommitmentConcrete`: `hachiCommitment` at `nonrecursiveLiftCom`. Every part of it is
  computable.

## Main statements

* `hachiCommitmentConcrete_fixedOracleCorrectness`: correctness under every fixed answer table and
  every challenge sampler, as a corollary of `hachiCommitment_fixedOracleCorrectness`.

## Implementation notes

`nonrecursiveLiftCom` and its `DecidableEq` instance were split out of the legacy `Concrete.lean`
with unchanged names and statements, so that they do not depend on the legacy protocol layer. The
legacy file imports this one. `hachiCommitmentConcrete` replaces the legacy
`hachiNonrecursiveConcrete`, and its correctness theorem replaces
`hachiNonrecursiveConcrete_perfectCorrectness`.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
  Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open RingSwitching RingSwitching.Lift
open OracleComp OracleSpec Interactive

section Concrete

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)] {α : ℕ}
variable {innerRows outerRows dRows m r M m₁ : Nat} {ω : ℕ}
variable {F : Type} [Field F] [BEq F] [LawfulBEq F]
variable {τ zBound : Nat}

local notation "δ" P => Nat.clog (HonestRangeParams.b P) q
local notation "μ₀" P =>
  rlinCols innerRows (Nat.clog (HonestRangeParams.b P) q) (Nat.clog (HonestRangeParams.b P) q)
    τ m r
local notation "n₀" => rlinRows innerRows outerRows dRows

/-- The concrete lift commitment of the nonrecursive chain: `hachiLiftCom` at the chain's own
shortness parameters (`bound = P.γ`, digit base `bDig = P.bZero`). The Ajtai key is now
`μ₀ + n₀·δ` columns wide, `δ = clog_{bZero} q`, because the quotient block committed is its base-
`bZero` **digits** rather than the raw rows — which is what makes a member of
`LiftCom.Collision` a short kernel vector of `D`. Named so the scheme and its correctness
corollary below cannot drift apart. -/
def nonrecursiveLiftCom (P : HonestRangeParams q)
    (D : Simple.PublicParams 𝓜(q, α) dRows ((μ₀ P) + n₀ * rhoDigitCount q P.bZero)) :
    LiftCom (LiftedWitness 𝓜(q, α) (μ₀ P) n₀) (liftShort 𝓜(q, α) P.γ P.bZero) :=
  hachiLiftCom 𝓜(q, α) P.γ P.bZero D

/-- `DecidableEq` on the concrete commitment space, derived from `DecidableEq (Rq Φ)` — no
`Classical.dec`. Stated as an instance so the `[DecidableEq K.TCom]` arguments of the chain are
discharged by synthesis at this instantiation. -/
instance instDecidableEqNonrecursiveLiftComTCom (P : HonestRangeParams q)
    (D : Simple.PublicParams 𝓜(q, α) dRows ((μ₀ P) + n₀ * rhoDigitCount q P.bZero)) :
    DecidableEq (nonrecursiveLiftCom (α := α) P D).TCom :=
  inferInstanceAs (DecidableEq (CarrierCom 𝓜(q, α) dRows))

variable {ι : Type} (ambient : OracleSpec.{0, 0} ι)

/-- **Nonrecursive Hachi at the concrete lift commitment**: `hachiCommitment` at
`nonrecursiveLiftCom P D`. Setup, commitment, the honest opening prover and the verifier are all
computable. -/
def hachiCommitmentConcrete (P : HonestRangeParams q)
    [SampleableType (Simple.PublicParams 𝓜(q, α) innerRows ((2 ^ m) * Nat.clog P.b q))]
    [SampleableType
      (Simple.PublicParams 𝓜(q, α) outerRows ((2 ^ r) * (innerRows * Nat.clog P.b q)))]
    [SampleableType (Simple.PublicParams 𝓜(q, α) dRows ((2 ^ r) * Nat.clog P.b q))]
    (D : Simple.PublicParams 𝓜(q, α) dRows ((μ₀ P) + n₀ * rhoDigitCount q P.bZero))
    (hcap : zBound ≤ balancedDigitCapacity P.b τ)
    (hd : 0 < 𝓜(q, α).φ.natDegree) (φF : ZMod q →+* F) :
    FunctionalCommitment ambient (CMlPolynomial (Rq 𝓜(q, α)) (r + m))
      multilinearEvalOracleInterface :=
  hachiCommitment (F := F) (ω := ω) (M := M) (m₁ := m₁) ambient P hcap
    (nonrecursiveLiftCom (α := α) P D) hd φF

/-- **Correctness of nonrecursive Hachi at the concrete lift commitment**, under every fixed
answer table and every challenge sampler. It is `hachiCommitment_fixedOracleCorrectness` at
`K := nonrecursiveLiftCom P D`: correctness does not inspect the lift commitment. -/
theorem hachiCommitmentConcrete_fixedOracleCorrectness (P : HonestRangeParams q)
    [SampleableType (Simple.PublicParams 𝓜(q, α) innerRows ((2 ^ m) * Nat.clog P.b q))]
    [SampleableType
      (Simple.PublicParams 𝓜(q, α) outerRows ((2 ^ r) * (innerRows * Nat.clog P.b q)))]
    [SampleableType (Simple.PublicParams 𝓜(q, α) dRows ((2 ^ r) * Nat.clog P.b q))]
    (D : Simple.PublicParams 𝓜(q, α) dRows ((μ₀ P) + n₀ * rhoDigitCount q P.bZero))
    (hcap : zBound ≤ balancedDigitCapacity P.b τ) (hzb : 2 ^ r * ω * (P.b / 2) ≤ zBound)
    (hd : 0 < 𝓜(q, α).φ.natDegree) (φF : ZMod q →+* F)
    (hμn : ((μ₀ P) + n₀ * rhoDigitCount q P.bZero) * 𝓜(q, α).φ.natDegree ≤ 2 ^ (M + 1))
    (hZeroγ : P.bZero - 1 ≤ P.γ)
    (chal : (hachiCommitmentConcrete (F := F) (ω := ω) (M := M) (m₁ := m₁) ambient P D hcap hd
      φF).ChallengeSampler) :
    (hachiCommitmentConcrete (F := F) (ω := ω) (M := M) (m₁ := m₁) ambient P D hcap hd
      φF).FixedOracleCorrectness chal :=
  hachiCommitment_fixedOracleCorrectness ambient P hcap hzb (nonrecursiveLiftCom (α := α) P D) hd
    φF hμn hZeroγ chal

end Concrete

end ArkLib.Lattices.Ajtai.InnerOuter
