/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Context
public import ArkLib.ProofSystem.Plonk.Encoding.Basic
public import ArkLib.Relation.OracleInterface.CPolynomial

/-!
# The common input of PLONK and its oracles

This file fixes the data that the prover and the verifier of PLONK share before the protocol
starts, and the oracles that the prover sends in its first two rounds. It follows GWZC19,
Section 8.3, without blinding: the common preprocessed input is a circuit with `ℓ` public inputs
and `n` gates, prepared on the subgroup `H = {1, ω, …, ω ^ (N - 1)}` of the `N`-th roots of unity,
where `N = ℓ + n`. The first `ℓ` rows of the prepared circuit hold the public inputs
(`Plonk.ConstraintSystem.prepare`), and row `i` sits at `ω ^ i`.

In round 1 the prover sends the three wire polynomials `a₀, a₁, a₂` (the paper's `a, b, c`) as
one oracle, the wire table `Wires ix`. In round 2 it sends the accumulator `Z` (the paper's `z`)
as a second oracle. Both oracles hold executable polynomials of degree less than `N`
(`CompPoly.CPolynomial.DegreeLT F N`), which answer an evaluation query with their value. The
wire table answers a query `⟨c, ζ⟩` with `a_c(ζ)`.

The file also states the relation that the wire table must satisfy, `Plonk.wireRelation`: the gate
residual of the prepared circuit vanishes on `H`, and the wire polynomials respect the copy
constraints. The relations sit here, apart from the protocol, which lets the security statements
and the circuit endpoints import them alone.

## Main definitions

* `Plonk.Index F`: the common preprocessed input of PLONK. Its derived data are the domain size
  `ix.N`, the evaluation domain `ix.domain`, the certified finite domain `ix.subgroupDomain` of
  the zero test, its point set `ix.points` and the circuit `ix.prepared` with zero public
  constants.
* `Plonk.Wires ix`: the wire table, three polynomials of degree less than `N`, with its oracle
  interface `Plonk.wireInterface ix`.
* `Plonk.WireBundle ix`, `Plonk.AccBundle ix`: the oracles after round 1 and after the
  accumulator of round 2.
* `Plonk.wiresHandle ix`, `Plonk.accHandle ix`: the handles through which the verifier queries the
  wire table and the accumulator.
* `Plonk.wireRelation ix`, `Plonk.wireLanguage ix`: the input relation of PLONK on a wire table,
  and the claims after round 1.

## Main statements

* `Plonk.Index.N_pos`: the domain is not empty.
* `Plonk.mem_wireLanguage`: a claim after round 1 lies in `wireLanguage ix` exactly when the sent
  wire table satisfies `wireRelation ix`.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Sections 5 to 8.
-/

@[expose] public section

namespace Plonk

open CompPoly Interactive Interactive.Choreo

/-- **The common preprocessed input of PLONK.** A circuit `cs` with `m` variables, `n` gates and
`ℓ ≤ m` public inputs, a primitive `(ℓ + n)`-th root of unity `ω`, and the coset labels of the
permutation argument on the domain of the powers of `ω`. The domain has `N = ℓ + n` rows: the
first `ℓ` rows hold the public inputs, and the other `n` rows hold the gates of `cs`. The domain
size is at least two. -/
structure Index (F : Type) [Field F] where
  /-- The number of variables of the circuit. -/
  m : ℕ
  /-- The number of gates of the circuit. -/
  n : ℕ
  /-- The number of public inputs. -/
  ℓ : ℕ
  /-- The circuit, before the public-input rows are added. -/
  cs : ConstraintSystem F m n
  /-- The public inputs are among the variables. -/
  hℓ : ℓ ≤ m
  /-- The generator of the subgroup `H` of the rows. -/
  ω : F
  /-- `ω` is a primitive root of unity of order `ℓ + n`, the number of rows. -/
  hω : IsPrimitiveRoot ω (ℓ + n)
  /-- The coset multipliers `1, k₁, k₂`, whose cosets of `H` are disjoint. They label the wire
  positions in the permutation argument. -/
  labels : CosetLabels (EvaluationDomain.primitiveRoot ω hω)
  /-- The domain has at least two rows. -/
  two_le : 2 ≤ ℓ + n

namespace Index

variable {F : Type} [Field F] (ix : Index F)

/-- **The domain size** `N = ℓ + n`: the public-input rows and the gate rows. -/
abbrev N : ℕ := ix.ℓ + ix.n

/-- **The evaluation domain**: row `i` sits at `ω ^ i`, for `i < N`. -/
abbrev domain : EvaluationDomain F ix.N := EvaluationDomain.primitiveRoot ix.ω ix.hω

/-- The domain has at least one row. The nodal polynomial of the rows is then `X ^ N - 1`. -/
theorem N_pos : 0 < ix.N :=
  lt_of_lt_of_le two_pos ix.two_le

/-- **The subgroup `H`** of the `N`-th roots of unity, the points `ω ^ i` for `i < N`. The
vanishing claims of PLONK are claims on `H`. -/
abbrev points : Finset F := rootsOfUnityPoints ix.ω ix.hω

/-- **The certified domain of the zero test**: the points `H`, with the nodal polynomial
`X ^ N - 1` evaluated as `ζ ^ N - 1`. -/
abbrev subgroupDomain : FiniteDomainQuotient.Domain F :=
  FiniteDomainQuotient.rootsOfUnityDomain ix.ω ix.hω ix.N_pos

/-- **The prepared circuit with zero public constants.** The first `ℓ` rows are the equality
gates of the public inputs, with the constant `0`. The other rows are the gates of `cs`. The
selector and permutation polynomials of PLONK are those of this circuit. The public input enters
the gate residual only through the public-input polynomial `PI(x)`. -/
abbrev prepared : ConstraintSystem F ix.m ix.N := ix.cs.prepare ix.hℓ fun _ => 0

end Index

variable {F : Type} [Field F] (ix : Index F)

/-- **The wire table**: the three wire polynomials `a₀, a₁, a₂` of the paper's round 1 (its
`a, b, c`), each of degree less than `N`. -/
abbrev Wires : Type := Fin 3 → CPolynomial.DegreeLT F ix.N

/-- **The oracle interface of the wire table.** A query `⟨c, ζ⟩` asks for the value `a_c(ζ)` of
wire polynomial `c` at `ζ`. -/
abbrev wireInterface : OracleInterface (Wires ix) :=
  OracleInterface.instProdForall fun _ : Fin 3 => CPolynomial.DegreeLT F ix.N

/-- **The oracles after round 1**: no input oracle, and the wire table that the prover sends.
This is the output bundle of `Choreo.attachWitness (wireInterface ix)`. -/
abbrev WireBundle : OracleBundle :=
  OracleBundle.empty.sum (OracleBundle.of (Wires ix) (wireInterface ix))

/-- **The oracles after the accumulator**: the wire table and the accumulator `Z`, a polynomial
of degree less than `N` that answers evaluation queries. This is the output bundle of the grand
product of round 2. -/
abbrev AccBundle : OracleBundle :=
  (WireBundle ix).sum
    (OracleBundle.of (CPolynomial.DegreeLT F ix.N) CPolynomial.DegreeLT.instOracleInterface)

/-- **The handle of the wire table** in the oracles after the accumulator. The verifier queries
`a_c(ζ)` through it with the query `⟨c, ζ⟩`. -/
def wiresHandle : OracleHandle (.base (AccBundle ix)) ⟨Wires ix, wireInterface ix⟩ :=
  (OracleMap.snd _ _).comp (OracleMap.fst _ _)

/-- **The handle of the accumulator** in the oracles after the accumulator. The verifier queries
`Z(ζ)` through it with the query `ζ`. -/
def accHandle :
    OracleHandle (.base (AccBundle ix))
      ⟨CPolynomial.DegreeLT F ix.N, CPolynomial.DegreeLT.instOracleInterface⟩ :=
  OracleMap.snd _ _

variable [DecidableEq F]

/-- **The input relation of PLONK** is the set of pairs `((x, ()), a)` where the wire table
`a` satisfies the prepared circuit with public input `x`. The gate residual
`q_L a₀ + q_R a₁ + q_O a₂ + q_M a₀ a₁ + q_C + PI(x)` vanishes on `H`, and the values of the
wire polynomials on `H` respect the copy constraints (`Plonk.PolynomialRelation`). -/
def wireRelation : Set (((Fin ix.ℓ → F) × OracleBundle.empty.Data) × Wires ix) :=
  {q | PolynomialRelation ix.domain ix.cs ix.hℓ q.1.1 fun c => (q.2 c).toPoly}

/-- Membership in the wire relation tests the three wire polynomials on the public input. -/
@[simp] theorem mem_wireRelation_iff (q : (Fin ix.ℓ → F) × OracleBundle.empty.Data)
    (a : Wires ix) :
    (q, a) ∈ wireRelation ix ↔ PolynomialRelation ix.domain ix.cs ix.hℓ q.1 fun c => (a c).toPoly :=
  Iff.rfl

/-- **The claims after round 1.** A claim is a public input `x` with the oracle data `((), a)`,
where `a` is the wire table that the prover sent. It lies in the language when `a` satisfies the
input relation with public input `x`. -/
def wireLanguage : Set ((Fin ix.ℓ → F) × (WireBundle ix).Data) :=
  (fun q => ((q.1, ()), q.2.2)) ⁻¹' wireRelation ix

/-- A claim `(x, ((), a))` lies in `wireLanguage ix` exactly when the wire table `a` satisfies
`wireRelation ix` with public input `x`. -/
theorem mem_wireLanguage (x : Fin ix.ℓ → F) (a : Wires ix) :
    (x, ((), a)) ∈ wireLanguage ix ↔ ((x, ()), a) ∈ wireRelation ix :=
  Iff.rfl

end Plonk
