/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.Opening
public import ArkLib.Commitments.FunctionalCommitment.PlainScript

/-!
# Nonrecursive Hachi as a functional commitment

This file packages the honest Hachi committer and the native opening script `hachiOpening` as a
functional commitment to multilinear polynomials over `R_q = Z_q[X]/(X^{2^α} + 1)`, with the
evaluation oracle `multilinearEvalOracleInterface` [NOZ26]. Setup samples the Ajtai keys
(`keygen`), commitment is the balanced base-`b` commitment `commit`, and the opening for a query
`x` runs `hachiOpening` on the claim `(cm, x, y)`.

## Main definitions

* `hachiCommitment`: nonrecursive Hachi as a `FunctionalCommitment`, built by
  `FunctionalCommitment.ofPlainScript`.
* `hachiOpeningRel`: the input relation of the opening for a query, the honest commitment-input
  relation `relCommitInput` at the public parameters in the statement.

## Main statements

* `hachiCommitment_fixedOracleCorrectness`: the honest opening is accepted under every fixed
  answer table and every challenge sampler.
* `hachiCommitment_correctness`: correctness with error `0` under the lazy random oracle.

## Implementation notes

Both theorems follow from `hachiOpening_perfectlyComplete` through
`FunctionalCommitment.fixedOracleCorrectness_ofPlainScript_of_perfectlyComplete` and
`FunctionalCommitment.correctness_ofPlainScript_of_perfectlyComplete`. The honest committer is
deterministic, so every commitment it outputs lies in `relCommitInput`. `hachiCommitment` replaces
the legacy `Commitment.Scheme` `hachiNonrecursive`, and the two theorems replace
`hachiNonrecursive_perfectCorrectness` (`Legacy/Correctness.lean`).

The commitment is generic in the shared oracle `ambient`. Setup and commitment make no query to
it, and the opening is a plain script, which makes none either.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
  Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

open CompPoly ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus
open RingSwitching RingSwitching.Lift
open OracleComp OracleSpec Interactive

namespace ArkLib.Lattices.Ajtai.InnerOuter

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)] {α : ℕ}
variable {innerRows outerRows dRows m r M m₁ : ℕ} {ω τ zBound : ℕ}
variable {F : Type} [Field F] [BEq F] [LawfulBEq F]
variable {ι : Type} (ambient : OracleSpec.{0, 0} ι)

local notation "δ" P => Nat.clog (HonestRangeParams.b P) q
local notation "μ₀" P =>
  rlinCols innerRows (Nat.clog (HonestRangeParams.b P) q) (Nat.clog (HonestRangeParams.b P) q)
    τ m r
local notation "n₀" => rlinRows innerRows outerRows dRows

/-- **The input relation of the Hachi opening at the query `x`.** The statement is the public
parameters, the commitment and the claimed value `(pp, cm, y)`, and the prover holds the data and
its decommitment. The relation is `relCommitInput` at `pp` on the claim `(cm, x, y)`. -/
def hachiOpeningRel (P : HonestRangeParams q) (x : Vector (Rq 𝓜(q, α)) (r + m)) :
    Set (((Hachi.PublicParamsD 𝓜(q, α) innerRows (2 ^ m) (δ P) outerRows (2 ^ r) (δ P) dRows ×
        Commitment 𝓜(q, α) outerRows × Rq 𝓜(q, α)) × Unit) ×
      (CMlPolynomial (Rq 𝓜(q, α)) (r + m) ×
        Decomp 𝓜(q, α) innerRows (2 ^ m) (δ P) (2 ^ r) (δ P))) :=
  {z | ((z.1.1.2.1, ⟨x, z.1.1.2.2⟩), z.2) ∈ relCommitInput P.b P.hb z.1.1.1}

/-- **Nonrecursive Hachi as a functional commitment.** The data is a multilinear
polynomial over `R_q` with `r + m` variables, and a query is an evaluation point. Setup samples
the Ajtai keys (`keygen`) and keeps the committer key. Commitment is the honest balanced
commitment `commit`, with the decommitment as the committer's state. The opening for the query
`x` runs the native script `hachiOpening` on the claim `(cm, x, y)` at the public parameters
`pp`.

The opening's nested zero-check checks the `R^lin` rows `i < 2 ^ m₁` only, so the verifier checks
all `n₀` rows only under the row coverage `n₀ ≤ 2 ^ m₁`. The correctness theorems below hold for
every `m₁`. -/
def hachiCommitment (P : HonestRangeParams q)
    [SampleableType (Simple.PublicParams 𝓜(q, α) innerRows ((2 ^ m) * Nat.clog P.b q))]
    [SampleableType
      (Simple.PublicParams 𝓜(q, α) outerRows ((2 ^ r) * (innerRows * Nat.clog P.b q)))]
    [SampleableType (Simple.PublicParams 𝓜(q, α) dRows ((2 ^ r) * Nat.clog P.b q))]
    (hcap : zBound ≤ balancedDigitCapacity P.b τ)
    (K : LiftCom (LiftedWitness 𝓜(q, α) (μ₀ P) n₀) (liftShort 𝓜(q, α) P.γ P.bZero))
    [BEq K.TCom] (hd : 0 < 𝓜(q, α).φ.natDegree) (φF : ZMod q →+* F) :
    FunctionalCommitment ambient (CMlPolynomial (Rq 𝓜(q, α)) (r + m))
      multilinearEvalOracleInterface :=
  FunctionalCommitment.ofPlainScript
    (Prod.fst <$> liftComp (keygen (innerRows := innerRows) (outerRows := outerRows)
      (dRows := dRows) (m := m) (r := r) (α := α) P.b) (unifSpec + ambient))
    (fun pp data => pure (commit P.b P.hb pp data))
    (fun _ => hachiOpeningProtocolSpec F 𝓜(q, α) dRows ω r K.TCom M m₁ P.bZero (μ₀ P) n₀)
    (fun x stmt =>
      hachiOpening (F := F) (ω := ω) (M := M) (m₁ := m₁) P stmt.1 hcap K hd φF
        (stmt.2.1, ⟨x, stmt.2.2⟩))

/-- The honest commitment lands in the opening's input relation: the committer is
deterministic, and the claimed answer is the polynomial's evaluation at the query. -/
theorem mem_hachiOpeningRel_of_commit (P : HonestRangeParams q)
    (pp : Hachi.PublicParamsD 𝓜(q, α) innerRows (2 ^ m) (δ P) outerRows (2 ^ r) (δ P) dRows)
    (data : CMlPolynomial (Rq 𝓜(q, α)) (r + m)) (x : Vector (Rq 𝓜(q, α)) (r + m)) :
    (((pp, (commit P.b P.hb pp data).1, CMlPolynomial.eval data x), ()),
        (data, (commit P.b P.hb pp data).2)) ∈ hachiOpeningRel P x :=
  ⟨rfl, rfl⟩

/-- **The opening for each query is perfectly complete** from `hachiOpeningRel`: it is
`hachiOpening_perfectlyComplete` on the claim `(cm, x, y)`. -/
theorem hachiCommitment_opening_perfectlyComplete (P : HonestRangeParams q)
    (hcap : zBound ≤ balancedDigitCapacity P.b τ) (hzb : 2 ^ r * ω * (P.b / 2) ≤ zBound)
    (K : LiftCom (LiftedWitness 𝓜(q, α) (μ₀ P) n₀) (liftShort 𝓜(q, α) P.γ P.bZero))
    [BEq K.TCom] [LawfulBEq K.TCom] (hd : 0 < 𝓜(q, α).φ.natDegree) (φF : ZMod q →+* F)
    (hμn : ((μ₀ P) + n₀ * rhoDigitCount q P.bZero) * 𝓜(q, α).φ.natDegree ≤ 2 ^ (M + 1))
    (hZeroγ : P.bZero - 1 ≤ P.γ) (x : Vector (Rq 𝓜(q, α)) (r + m)) :
    Choreo.PerfectlyComplete
      (fun stmt : Hachi.PublicParamsD 𝓜(q, α) innerRows (2 ^ m) (δ P) outerRows (2 ^ r) (δ P)
          dRows × Commitment 𝓜(q, α) outerRows × Rq 𝓜(q, α) =>
        hachiOpening (F := F) (ω := ω) (M := M) (m₁ := m₁) P stmt.1 hcap K hd φF
          (stmt.2.1, ⟨x, stmt.2.2⟩))
      (hachiOpeningRel P x) Set.univ := by
  rintro ⟨⟨pp, cm, y⟩, u⟩ w hIn obs hobs
  exact hachiOpening_perfectlyComplete (F := F) (ω := ω) (M := M) (m₁ := m₁) P pp hcap hzb K hd
    φF hμn hZeroγ ((cm, ⟨x, y⟩), u) w hIn obs hobs

/-- **Correctness of nonrecursive Hachi under every fixed answer table.** For every challenge
sampler, every honest opening of an honest commitment is accepted. The hypotheses are those of
`hachiOpening_perfectlyComplete`. -/
theorem hachiCommitment_fixedOracleCorrectness (P : HonestRangeParams q)
    [SampleableType (Simple.PublicParams 𝓜(q, α) innerRows ((2 ^ m) * Nat.clog P.b q))]
    [SampleableType
      (Simple.PublicParams 𝓜(q, α) outerRows ((2 ^ r) * (innerRows * Nat.clog P.b q)))]
    [SampleableType (Simple.PublicParams 𝓜(q, α) dRows ((2 ^ r) * Nat.clog P.b q))]
    (hcap : zBound ≤ balancedDigitCapacity P.b τ) (hzb : 2 ^ r * ω * (P.b / 2) ≤ zBound)
    (K : LiftCom (LiftedWitness 𝓜(q, α) (μ₀ P) n₀) (liftShort 𝓜(q, α) P.γ P.bZero))
    [BEq K.TCom] [LawfulBEq K.TCom] (hd : 0 < 𝓜(q, α).φ.natDegree) (φF : ZMod q →+* F)
    (hμn : ((μ₀ P) + n₀ * rhoDigitCount q P.bZero) * 𝓜(q, α).φ.natDegree ≤ 2 ^ (M + 1))
    (hZeroγ : P.bZero - 1 ≤ P.γ)
    (chal : (hachiCommitment (F := F) (ω := ω) (M := M) (m₁ := m₁) ambient P hcap K hd
      φF).ChallengeSampler) :
    (hachiCommitment (F := F) (ω := ω) (M := M) (m₁ := m₁) ambient P hcap K hd
      φF).FixedOracleCorrectness chal :=
  FunctionalCommitment.fixedOracleCorrectness_ofPlainScript_of_perfectlyComplete
    (fun x => hachiOpeningRel P x)
    (fun _ pp _ data committed hcommitted x => by
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hcommitted
      subst hcommitted
      exact mem_hachiOpeningRel_of_commit P pp data x)
    (fun x => hachiCommitment_opening_perfectlyComplete P hcap hzb K hd φF hμn hZeroγ x) chal

/-- **Correctness of nonrecursive Hachi with error `0`** under the lazy random oracle, for every
challenge sampler, every initial cache and every class of data choosers. -/
theorem hachiCommitment_correctness [DecidableEq ι] [∀ i, SampleableType (ambient i)]
    (P : HonestRangeParams q)
    [SampleableType (Simple.PublicParams 𝓜(q, α) innerRows ((2 ^ m) * Nat.clog P.b q))]
    [SampleableType
      (Simple.PublicParams 𝓜(q, α) outerRows ((2 ^ r) * (innerRows * Nat.clog P.b q)))]
    [SampleableType (Simple.PublicParams 𝓜(q, α) dRows ((2 ^ r) * Nat.clog P.b q))]
    (hcap : zBound ≤ balancedDigitCapacity P.b τ) (hzb : 2 ^ r * ω * (P.b / 2) ≤ zBound)
    (K : LiftCom (LiftedWitness 𝓜(q, α) (μ₀ P) n₀) (liftShort 𝓜(q, α) P.γ P.bZero))
    [BEq K.TCom] [LawfulBEq K.TCom] (hd : 0 < 𝓜(q, α).φ.natDegree) (φF : ZMod q →+* F)
    (hμn : ((μ₀ P) + n₀ * rhoDigitCount q P.bZero) * 𝓜(q, α).φ.natDegree ≤ 2 ^ (M + 1))
    (hZeroγ : P.bZero - 1 ≤ P.γ)
    (chal : (hachiCommitment (F := F) (ω := ω) (M := M) (m₁ := m₁) ambient P hcap K hd
      φF).ChallengeSampler)
    (cache : ambient.QueryCache)
    (choosers : Set (hachiCommitment (F := F) (ω := ω) (M := M) (m₁ := m₁) ambient P hcap K hd
      φF).DataChooser) :
    (hachiCommitment (F := F) (ω := ω) (M := M) (m₁ := m₁) ambient P hcap K hd
      φF).Correctness (pure cache) ambient.randomOracle chal choosers 0 :=
  (hachiCommitment_fixedOracleCorrectness ambient P hcap hzb K hd φF hμn hZeroγ chal).correctness
    cache choosers

end ArkLib.Lattices.Ajtai.InnerOuter
