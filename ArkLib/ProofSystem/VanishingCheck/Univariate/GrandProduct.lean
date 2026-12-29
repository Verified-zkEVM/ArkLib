/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Polynomial.CyclicAccumulator
public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Security.RoundByRound.Tree
public import ArkLib.Relation.OracleInterface.CPolynomial

/-!
# The grand product over a multiplicative subgroup

The grand product works with univariate polynomials over a field `F`. Let `ω` be a primitive
`N`-th root of unity, and let `H = {1, ω, …, ω ^ (N - 1)}` be the subgroup of the `N`-th roots of
unity. The input claim of the stage is that a numerator `num` and a denominator `den` have the
same product over `H`, `∏ x ∈ H, num(x) = ∏ x ∈ H, den(x)`. The statement and the input oracle data
determine both polynomials. The prover sends one new polynomial oracle, the accumulator `Z` of
degree less than `N`. The stage reduces the claim to two claims about `Z`. The first is the
normalization `Z(1) = 1`. The second is that the recurrence residual `Z(ωX) · den - Z · num`
vanishes on `H`. A later zero test checks the vanishing. Written in the `protocol` notation, the
stage reads

```
-- G.grandProduct ω hω
protocol
  input s, oracles o
  prover sends oracle Z : CPolynomial.DegreeLT F N := G.honestAccumulator ω hω s o
  output s, oracles (o, Z)
```

The honest prover sends the interpolant of the ratio prefix products: for `i < N`, its value at
`ω ^ i` is `∏ j < i, num(ω ^ j) / den(ω ^ j)`. The verifier makes no check and forwards the claim.
The output oracles are the input oracles paired with `Z`. A claim also carries a frame claim, a
set of statements and oracle data that the stage passes on unchanged. PLONK puts the vanishing of
its gate residual there.

Let `0 < N`. If the products agree and `den` is nonzero on `H`, the honest accumulator is
normalized and satisfies the recurrence on `H` (`grandProduct_perfectlyComplete`). The
completeness theorem fixes `H` to be the `N`-th roots of unity. The stage is round-by-round
sound with error `0` (`grandProduct_rbrSoundnessUsing`). The verifier draws no challenge, and no
oracle `Z` makes a false claim true. Suppose that `Z(1) = 1` and that the recurrence
`Z(ωx) · den(x) = Z(x) · num(x)` holds at every point `x` of `H`. Induction along the rows from
`Z(1) = 1` gives `Z(ω ^ i) · ∏ j < i, den(ω ^ j) = ∏ j < i, num(ω ^ j)` for every `i ≤ N`. At
`i = N` the point `ω ^ N` is `1` again, and `Z(1) = 1` gives equal products. Both ends of the
telescoping product use the normalization. The argument multiplies and never divides. It
therefore gives equal products even when `den` has a zero on `H`
(`CyclicAccumulator.accumulator_products_eq`). The output language keeps the normalization: the
recurrence alone holds for `Z = 0`, whatever the products.

The recurrence residual has the generic orientation `Z(ωX) · den - Z · num`
(`CyclicAccumulator.recurrenceResidual`). PLONK's permutation residual
`perm = Z · num - Z(ωX) · den` is its negation (GWZC19, Section 8.3, round 3). PLONK states its
claims with `perm`. To batch `perm` with its other residuals, PLONK needs a lemma that converts the
output claim of this stage into the vanishing of `perm`. A polynomial vanishes on `H` exactly when
its negation does.

## Relation to the multivariate grand products

The multivariate grand products in ArkLib are mathematics, not protocols.
`MvPolynomial.grandProductPoly`, in `ArkLib/Data/MvPolynomial/GrandProduct.lean`, is the product
of the factors `X - fingerprint(t)` over a multiset of tuples `t`. The file bounds the probability
that the products of two different multisets agree at a uniform point of the full grid.
`BitZ.GrandProductClaim`, in `ArkLib/Commitments/Functional/BitZ/FixedWitnessError.lean`, is the
claim that BitZ passes to a grand-product argument, and ArkLib has no protocol that checks it.

## Main definitions

* `VanishingCheck.Univariate.GrandProduct F Stmt In dN dQ`: a grand-product claim, with a
  numerator of degree at most `dN`, a denominator of degree at most `dQ` and a frame claim.
* `VanishingCheck.Univariate.GrandProduct.honestAccumulator G ω hω s o`: the honest accumulator,
  as an executable polynomial of degree less than `N`.
* `VanishingCheck.Univariate.GrandProduct.inLanguage G H`: the claims in the frame whose
  numerator and denominator have the same product over `H`.
* `VanishingCheck.Univariate.GrandProduct.honestInLanguage G H`: the claims of `G.inLanguage H`
  whose denominator is nonzero on `H`.
* `VanishingCheck.Univariate.GrandProduct.outLanguage G ω N H`: the claims in the frame with an
  accumulator `Z` such that `Z(1) = 1` and the recurrence residual vanishes on `H`.
* `VanishingCheck.Univariate.grandProductProtocolSpec F N`: the protocol of the stage, one oracle
  message.
* `VanishingCheck.Univariate.GrandProduct.grandProduct G ω hω`: the stage, as a `Choreo` script.

## Main statements

In these statements, `H` is `rootsOfUnityPoints ω hω`, the `N`-th roots of unity.

* `VanishingCheck.Univariate.eval_grandProduct`: the verifier makes no check and outputs the
  statement `s` with the oracle data `(o, Z)`.
* `VanishingCheck.Univariate.GrandProduct.honestAccumulator_mem_outLanguage`: on a claim of
  `G.honestInLanguage H`, the honest accumulator gives a claim of the output language, for
  `0 < N`.
* `VanishingCheck.Univariate.GrandProduct.mem_inLanguage_of_mem_outLanguage`: a claim of the
  output language with any accumulator comes from a claim of the input language.
* `VanishingCheck.Univariate.grandProduct_perfectlyComplete`: perfect completeness from
  `G.honestInLanguage H` to `G.outLanguage ω N H`, for `0 < N`.
* `VanishingCheck.Univariate.grandProduct_rbrSoundnessUsing`: round-by-round soundness with error
  `0` from `G.inLanguage H` to `G.outLanguage ω N H`.
* `VanishingCheck.Univariate.grandProduct_rbrKnowledgeSoundnessUsing`: round-by-round knowledge
  soundness with error `0` and witness `Unit`.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Section 5, the permutation
  argument.
-/

@[expose] public section

namespace VanishingCheck.Univariate

open scoped ENNReal Interactive.Choreo.ProtocolNotation
open CompPoly Interactive Interactive.Choreo Interaction OracleComp Polynomial CyclicAccumulator

/-- **A grand-product claim.** The statement and the data of the input oracles `In` determine an
executable numerator of degree at most `dN` and an executable denominator of degree at most `dQ`.
The claim also has a frame claim, which the stage passes on unchanged. -/
structure GrandProduct (F : Type) [Field F] [DecidableEq F] (Stmt : Type) (In : OracleBundle)
    (dN dQ : ℕ) where
  /-- The numerator of the claim with statement `s` and oracle data `o`. -/
  num : Stmt → In.Data → CPolynomial.DegreeLT F (dN + 1)
  /-- The denominator of the claim with statement `s` and oracle data `o`. -/
  den : Stmt → In.Data → CPolynomial.DegreeLT F (dQ + 1)
  /-- The frame claim: the statements and oracle data for which a claim of the stage holds, apart
  from the products. The stage passes it on unchanged. -/
  frame : Set (Stmt × In.Data)

variable {F : Type} [Field F] [DecidableEq F] {Stmt : Type} {In : OracleBundle} {dN dQ N : ℕ}

variable (F) in
/-- **The protocol of the grand product.** The prover sends one polynomial oracle of degree less
than `N`, which answers evaluation queries. -/
abbrev grandProductProtocolSpec (N : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.oracle (CPolynomial.DegreeLT F N) CPolynomial.DegreeLT.instOracleInterface
    OracleProtocolSpec.done

namespace GrandProduct

/-- **The honest accumulator** of the claim with statement `s` and oracle data `o`. Let
`num = G.num s o` and `den = G.den s o`. The honest accumulator is the polynomial of degree less
than `N` whose value at `ω ^ i`, for `i < N`, is the ratio prefix product
`∏ j < i, num(ω ^ j) / den(ω ^ j)` (`CyclicAccumulator.Computable.honestAccumulator`). -/
def honestAccumulator (G : GrandProduct F Stmt In dN dQ) (ω : F) (hω : IsPrimitiveRoot ω N)
    (s : Stmt) (o : In.Data) : CPolynomial.DegreeLT F N :=
  ⟨Computable.honestAccumulator ω hω (G.num s o).val (G.den s o).val,
    Computable.honestAccumulator_mem_degreeLT ω hω _ _⟩

/-- The Mathlib view of the executable honest accumulator is the mathematical honest
accumulator `CyclicAccumulator.honestAccumulator` of the Mathlib views of `num` and `den`. -/
@[simp]
theorem honestAccumulator_toPoly (G : GrandProduct F Stmt In dN dQ) (ω : F)
    (hω : IsPrimitiveRoot ω N) (s : Stmt) (o : In.Data) :
    (G.honestAccumulator ω hω s o).val.toPoly =
      (CyclicAccumulator.honestAccumulator ω hω (G.num s o).val.toPoly
        (G.den s o).val.toPoly).val :=
  Computable.honestAccumulator_toPoly ω hω _ _

variable (G : GrandProduct F Stmt In dN dQ)

/-- **The input claims of the grand product on `H`.** A claim is a statement `s` with oracle data
`o`. It lies in the language when it lies in the frame and the numerator and the denominator have
the same product over the finite set `H`: `∏ x ∈ H, num(x) = ∏ x ∈ H, den(x)`. -/
def inLanguage (H : Finset F) : Set (Stmt × In.Data) :=
  {q | q ∈ G.frame ∧
    ∏ x ∈ H, (G.num q.1 q.2).val.toPoly.eval x = ∏ x ∈ H, (G.den q.1 q.2).val.toPoly.eval x}

/-- A claim lies in `G.inLanguage H` exactly when it lies in the frame and the executable
numerator and denominator have the same product over `H`. -/
theorem mem_inLanguage (H : Finset F) (s : Stmt) (o : In.Data) :
    (s, o) ∈ G.inLanguage H ↔
      (s, o) ∈ G.frame ∧ ∏ x ∈ H, (G.num s o).val.eval x = ∏ x ∈ H, (G.den s o).val.eval x := by
  simp only [inLanguage, Set.mem_ofPred_eq, CPolynomial.eval_toPoly]

/-- **The honest input claims of the grand product on `H`**: the claims of `G.inLanguage H` whose
denominator is nonzero at every point of `H`. When `0 < N` and `H` is the `N`-th roots of unity
`rootsOfUnityPoints ω hω`, the honest accumulator gives an output claim on these claims, and the
stage is perfectly complete (`grandProduct_perfectlyComplete`). In a protocol, the stage
before the grand product makes the denominators nonzero outside a bad event at its challenge. -/
def honestInLanguage (H : Finset F) : Set (Stmt × In.Data) :=
  {q | q ∈ G.inLanguage H ∧ ∀ x ∈ H, (G.den q.1 q.2).val.toPoly.eval x ≠ 0}

/-- **The output claims of the grand product on `H`.** A claim is a statement `s` with oracle data
`(o, Z)`, where `Z` is the accumulator, an oracle of degree less than `N`. It lies in the language
when `(s, o)` lies in the frame, `Z(1) = 1`, and the recurrence residual
`Z(ωX) · den - Z · num` vanishes on `H` (`CyclicAccumulator.recurrenceResidual`). The
normalization `Z(1) = 1` is part of the claim: the recurrence alone holds for `Z = 0`. -/
def outLanguage (ω : F) (N : ℕ) (H : Finset F) :
    Set (Stmt × (In.sum (OracleBundle.of (CPolynomial.DegreeLT F N)
      CPolynomial.DegreeLT.instOracleInterface)).Data) :=
  {q | (q.1, q.2.1) ∈ G.frame ∧ q.2.2.val.toPoly.eval 1 = 1 ∧
    ZeroOn H (recurrenceResidual ω (G.num q.1 q.2.1).val.toPoly (G.den q.1 q.2.1).val.toPoly
      q.2.2.val.toPoly)}

/-- A claim `(s, (o, Z))` lies in `G.outLanguage ω N H` exactly when `(s, o)` lies in the frame,
`Z(1) = 1`, and the recurrence residual `Z(ωX) · den - Z · num` vanishes on `H`. -/
theorem mem_outLanguage (ω : F) (H : Finset F) (s : Stmt) (o : In.Data)
    (Z : CPolynomial.DegreeLT F N) :
    (s, (o, Z)) ∈ G.outLanguage ω N H ↔
      (s, o) ∈ G.frame ∧ Z.val.toPoly.eval 1 = 1 ∧
        ZeroOn H (recurrenceResidual ω (G.num s o).val.toPoly (G.den s o).val.toPoly
          Z.val.toPoly) :=
  Iff.rfl

/-- **The honest accumulator gives an output claim.** Let `0 < N`. On a claim of
`G.honestInLanguage H` with `H` the `N`-th roots of unity, the honest accumulator `Z` satisfies
`Z(1) = 1`, and the recurrence residual vanishes on `H`
(`CyclicAccumulator.honestAccumulator_zeroOn`). -/
theorem honestAccumulator_mem_outLanguage (ω : F) (hω : IsPrimitiveRoot ω N) (hN : 0 < N)
    {s : Stmt} {o : In.Data} (h : (s, o) ∈ G.honestInLanguage (rootsOfUnityPoints ω hω)) :
    (s, (o, G.honestAccumulator ω hω s o)) ∈ G.outLanguage ω N (rootsOfUnityPoints ω hω) := by
  obtain ⟨⟨hframe, hprod⟩, hden⟩ := h
  rw [mem_outLanguage, honestAccumulator_toPoly]
  exact ⟨hframe, honestAccumulator_zeroOn ω hω hN _ _ hden hprod⟩

/-- **An output claim comes from an input claim.** Let `H` be the `N`-th roots of unity. If
`(s, (o, Z))` lies in `G.outLanguage ω N H` for some accumulator `Z`, then `(s, o)` lies in
`G.inLanguage H`. Both ends of the telescoping product of the recurrence use `Z(1) = 1`
(`CyclicAccumulator.prod_eval_eq_of_zeroOn`). The statement needs neither `0 < N` nor nonzero
denominators. -/
theorem mem_inLanguage_of_mem_outLanguage (ω : F) (hω : IsPrimitiveRoot ω N) {s : Stmt}
    {o : In.Data} {Z : CPolynomial.DegreeLT F N}
    (h : (s, (o, Z)) ∈ G.outLanguage ω N (rootsOfUnityPoints ω hω)) :
    (s, o) ∈ G.inLanguage (rootsOfUnityPoints ω hω) := by
  obtain ⟨hframe, hone, hrec⟩ := h
  exact ⟨hframe, prod_eval_eq_of_zeroOn ω hω hone hrec⟩

/-- **The grand product** of the claim `G` over the `N`-th roots of unity, as a `Choreo` script
on a statement `s` with input oracles `o`. The prover sends the honest accumulator
`Z := G.honestAccumulator ω hω s o` as an oracle of degree less than `N`. The verifier makes no
check. The stage outputs the statement `s` with the input oracles `o` paired with `Z`. -/
def grandProduct (ω : F) (hω : IsPrimitiveRoot ω N) :
    OracleScript Stmt In Stmt
      (In.sum (OracleBundle.of (CPolynomial.DegreeLT F N) CPolynomial.DegreeLT.instOracleInterface))
      (grandProductProtocolSpec F N) Unit Unit :=
  protocol
    input s, oracles o
    prover sends oracle Z : CPolynomial.DegreeLT F N := G.honestAccumulator ω hω s o
    output s, oracles (o, Z)

end GrandProduct

variable (G : GrandProduct F Stmt In dN dQ) (ω : F) (hω : IsPrimitiveRoot ω N)

/-- **The verifier of the grand product.** On the statement `s`, the input oracle data `o` and
the accumulator `Z`, the verifier makes no check and outputs `s` with the oracle data `(o, Z)`. -/
@[simp]
theorem eval_grandProduct (s : Stmt) (o : In.Data) (Z : CPolynomial.DegreeLT F N) :
    (G.grandProduct ω hω s).eval o ⟨Z, ⟨⟩⟩ = ([], s, (o, Z)) :=
  rfl

/-- **Perfect completeness of the grand product.** Let `0 < N` and let `H` be the `N`-th roots of
unity. From a claim of `G.honestInLanguage H`, with equal products and a denominator that is
nonzero on `H`, every honest run accepts. The output claim carries the honest accumulator and
lies in `G.outLanguage ω N H` (`GrandProduct.honestAccumulator_mem_outLanguage`). -/
theorem grandProduct_perfectlyComplete (hN : 0 < N) :
    PerfectlyComplete (G.grandProduct ω hω)
      {x | x.1 ∈ G.honestInLanguage (rootsOfUnityPoints ω hω)}
      {x | x.1 ∈ G.outLanguage ω N (rootsOfUnityPoints ω hω)} := by
  rintro ⟨s, o⟩ w hrel obs hobs
  simp only [Choreo.jointRun, GrandProduct.grandProduct, Choreo.withInputOracles,
    Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_finish, Choreo.liftUnif_pure,
    simulateQ_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hobs
  rw [hobs]
  exact ⟨rfl, G.honestAccumulator_mem_outLanguage ω hω hN hrel⟩

/-- **Round-by-round soundness of the grand product**, with error `0` for every challenge
sampler, from `G.inLanguage H` to `G.outLanguage ω N H`, where `H` is the `N`-th roots of unity.
The verifier draws no challenge. Let the products differ. After the oracle message `Z`, the
state stays false: if `Z(1) = 1` and the recurrence held on `H`, the products would agree
(`GrandProduct.mem_inLanguage_of_mem_outLanguage`). The theorem needs no `0 < N`. -/
theorem grandProduct_rbrSoundnessUsing
    (draw : QueryImpl (challengeSpec oracleRoles (grandProductProtocolSpec F N)) ProbComp) :
    (oracleVerifier (G.grandProduct ω hω)).rbrSoundnessUsing
      (G.inLanguage (rootsOfUnityPoints ω hω)) (G.outLanguage ω N (rootsOfUnityPoints ω hω))
      draw 0 :=
  RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨s, o⟩ hfalse =>
    .oracleKeep fun Z => .done fun _ hacc => hfalse
      (G.mem_inLanguage_of_mem_outLanguage ω hω (s := s) (o := o) (Z := Z)
        ((oracleVerifier_validAcceptance_iff (G.grandProduct ω hω) s o _ _).mp hacc).2)

/-- **Round-by-round knowledge soundness of the grand product**, with witness `Unit` and error `0`
for every challenge sampler, where `H` is the `N`-th roots of unity. The input relation holds at
`(q, ())` when `q ∈ G.inLanguage H`, and a valid output is a claim of `G.outLanguage ω N H`. The
extractor returns `()` (`Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`). -/
theorem grandProduct_rbrKnowledgeSoundnessUsing
    (draw : QueryImpl (challengeSpec oracleRoles (grandProductProtocolSpec F N)) ProbComp) :
    (oracleVerifier (G.grandProduct ω hω)).rbrKnowledgeSoundnessUsing
      (fun q (_ : Unit) => q ∈ G.inLanguage (rootsOfUnityPoints ω hω))
      (fun _ _ out (_ : Unit) => out ∈ G.outLanguage ω N (rootsOfUnityPoints ω hω)) draw 0 :=
  Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    (grandProduct_rbrSoundnessUsing G ω hω draw)

end VanishingCheck.Univariate
