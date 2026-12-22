---
kind: paper
bibkey: BGKLSW26
title: "BitZ: proofs and commitments in arbitrary rings through binary fields"
year: 2026
bib_source: blueprint/src/references.bib
canonical_url: https://eprint.iacr.org/2026/2141
source_metadata: ../sources/BGKLSW26/metadata.yml
status: seeded
related_modules:
  - ArkLib/Commitments/Functional/BitZ/ExponentLift.lean
  - ArkLib/Commitments/Functional/BitZ/CrtVariant.lean
  - ArkLib/Commitments/Functional/BitZ/Round1.lean
  - ArkLib/Commitments/Functional/BitZ/Round2.lean
  - ArkLib/Commitments/Functional/BitZ/OutOfDomain.lean
  - ArkLib/Commitments/Functional/BitZ/Bitification.lean
  - ArkLib/Commitments/Functional/BitZ/FixedWitnessError.lean
  - ArkLib/Commitments/Functional/BitZ/BitifiedClaim.lean
  - ArkLib/Commitments/Functional/BitZ/HonestMessages.lean
  - ArkLib/Data/MvPolynomial/PrimeFingerprint.lean
  - ArkLib/Data/MvPolynomial/PrimeFingerprintProbability.lean
  - ArkLib/Data/MvPolynomial/LinearMvExtension.lean
  - ArkLib/ToMathlib/MvPolynomial/CoeffBound.lean
---

# BGKLSW26

## At A Glance

BitZ commits to a bit decomposition over a binary field and proves linear claims over an
arbitrary finitely generated ring. ArkLib provides the exponent lift and its CRT relaxation, the
algebraic implications for Rounds 1 and 2 of Construction 4.4, the out-of-domain collision bound
of Lemma B.2, and the bitification of a witness over a finitely generated ring.
These are supporting results for the protocol; there is no BitZ `Commitment.Scheme` instance or
composed round-by-round knowledge-soundness theorem.

The statement numbering below follows the **4 October 2026 ePrint revision**. The implementation
extends several algebraic statements to more general rings and keeps counting separate from
sampling.

## What ArkLib Uses From This Paper

| Paper statement | Lean interface | Scope |
| --- | --- | --- |
| Phase 3 of Construction 4.4; no-overflow argument in Theorem 4.7 | `BitZ.prod_bitFactor_eq_pow`, `BitZ.prod_bitFactor_eq_pow_iff_of_lt_orderOf`, `BitZ.prod_bitFactor_eq_pow_iff` | A bit-dependent grand product equals the generator raised to the integer dot product. Below the generator's order, equality of powers is equivalent to equality of the integers. |
| Remark A.1, Method 2 | `BitZ.sum_mul_eq_of_prod_bitFactor_eq_pow_of_coprime_orderOf`, `BitZ.sum_mul_eq_of_prod_bitFactor_eq_pow_of_coprime`, `BitZ.exists_prod_bitFactor_mod_eq_pow`, `BitZ.prod_bitFactor_eq_pow_and_exists_iff_of_coprime_orderOf`, `BitZ.coprime_two_pow_card_sub_one` | For one column, the grand product together with a second grand product of the weights reduced modulo `ℓ₁`, with a range-checked quotient `a < ℓ₁`, gives the integer inner product when `ℓ₁` is coprime to the order, `ℓ₁² < ord`, and the target is below `ℓ₁ · ord`; conversely, every honest inner product has such a quotient, so the two grand products with `∃ a < ℓ₁` are equivalent to the integer equality. The weights then only need to be below `\|F\| - 1`. In characteristic `2`, `\|F\| - 1` is coprime to every power of two. |
| Lemma 4.8 | `MvPolynomial.avg_zeroCountMod_div_le`, `MvPolynomial.avg_zeroCountMod_div_le_logb` | The count separates primes killing every coefficient from ordinary Schwartz–Zippel zeros. |
| Sampler of Lemmas 4.3 and 4.8 | `MvPolynomial.modPointSample`, `MvPolynomial.prEvent_fingerprint_eq_average`, `MvPolynomial.prEvent_fingerprint_le` | Native `Pr{…}` bounds for a uniform prime followed by a uniform point in that prime's field. |
| Round 1; Theorem 4.7 proof, equations (43)–(44) | `BitZ.claimPoly_ne_zero`, `BitZ.totalDegree_claimPoly_le`, `BitZ.natAbs_coeff_claimPoly_le`, `BitZ.prEvent_claim_le` | For a fixed false witness claim and a bounded prover message, the reduced claim succeeds with at most the fingerprinting error. |
| Construction 4.4, the honest messages `µ'` and (38); Lemma 4.12 for a bitified witness (the claim part of (65)) | `BitZ.honestMessage`, `BitZ.totalDegree_honestMessage_le`, `BitZ.natAbs_coeff_honestMessage_le`, `BitZ.map_honestMessage`, `BitZ.honestRound2Message`, `BitZ.round2Check_honestRound2Message`, `BitZ.grandProductClaim_honestRound2Message`, `BitZ.map_honestMessage_bitified`, `BitZ.map_honestMessage_coeffBits` | The honest first message has total degree at most `2D` and meets the verifier's bound `T · ℓ · N²`; the difference polynomial has bound `2 · T · ℓ · N²`. For a matrix of bits, the honest second message passes the check of Round 2 against the honest first message and satisfies the grand-product claim, for every modulus `q > 0`, point and unit, with no overflow bound. For a bitified witness, and in particular for the bits `coeffBits` of a witness with bounded digits, the canonical image of the honest first message is the original claim. |
| Round 2; Theorem 4.7 proof, equation (45); Remark 4.5 | `BitZ.sum_prod_mul_mul_eq_of_prod_bitFactor_eq_pow` | Range checks, grand products and the verifier's weighted-sum check imply the tensor claim over any commutative target ring. |
| Lemma B.2 | `BitZ.card_collisionSet_le`, `BitZ.prob_not_injOn_eval_le` | A fixed list of multilinear polynomials has collision probability at most `choose(Lδ, 2) · (2^r - 1) / \|F\|` at the structured OOD point. |
| Definition 4.9 (standard bitification matrix, closure); equation (46) | `BitZ.boundedCombos`, `BitZ.bitMatrix`, `BitZ.bitMatrix_mulVec_mem`, `BitZ.exists_bitification`, `BitZ.coeffBits`, `BitZ.bitMatrix_mulVec_coeffBits` | For every vector of bits, `L · g` has entries in the bounded set of sums `∑ⱼ hⱼ · γⱼ` with `hⱼ < 2^B`; every vector with entries in that set is `L · g` for the bits `coeffBits` of its coefficients. The family `γ` need not be injective. |
| Lemma 4.12; equation (47); Construction 4.13, Step 1 | `Matrix.dotProduct_map_mulVec`, `BitZ.dotProduct_map_bitMatrix_mulVec`, `BitZ.bitWeights`, `BitZ.bitMatrix_map_transpose_mulVec`, `BitZ.exists_witness_iff_exists_bits` | A ring homomorphism moves `L` across the inner product, the weights of the bitified claim are `v ⊗ (1, …, 2^{B-1}) ⊗ ψ(γ)`, and bitification preserves satisfiability of the claim. |
| Round 2 check (range and (39)) and Phase 3 claim (40); Theorem 4.7 proof, Rounds 1 and 2 together | `BitZ.Round2Check`, `BitZ.GrandProductClaim`, `BitZ.Round2Satisfiable`, `BitZ.sum_prod_mul_mul_eq_of_round2Satisfiable`, `BitZ.prEvent_round2Satisfiable_le` | For a fixed bit matrix with a false claim and a first message satisfying the Round 1 checks, the probability over the challenge that some second message passes the verifier's check of Round 2 and satisfies the grand-product claim is at most the Round 1 error. The overflow hypothesis `ℓ₁ · (q - 1) < \|F\| - 1` is necessary, and the check alone admits no such bound. |
| Lemma 4.12 (the claim part of equation (65)) and Remark 4.14; Theorem 4.15 proof, Rounds 1 and 2 | `BitZ.bitWeights_tensor`, `BitZ.dotProduct_bitWeights_tensor`, `BitZ.dotProduct_tensor_map_bitMatrix_mulVec`, `BitZ.prEvent_round2Satisfiable_le_bitified`, `BitZ.prEvent_round2Satisfiable_le_bitified_of_forall_mem_boundedCombos` | A tensor decomposition of the weights gives one of the bitified weights, and for bits the original claim is the bitified claim. The fixed-witness bound of Rounds 1 and 2 at the bitified length holds for a vector of bits on which the original claim fails, and, by `bitMatrix_mulVec_mem`, for every vector of bits when the original claim has no solution in `boundedCombos`. An eq vector is a tensor of eq vectors by `CompPoly.CMlPolynomialEval.eqTilde_append`. |

For Round 1, `T = choose(D + k, k)` counts monomials of total degree at most `D` in `k`
variables, and `ℓ` is the number of bits. The difference polynomial has degree at most `2D`.
Its nonvanishing follows from the false claim after applying the canonical ring homomorphism.

Writing `M = 2 · T · ℓ · N²`, the native Round 1 probability bound is
`floor(log_{qmin} M) / |P| + 2D / qmin`. The `_logb` counting form gives the paper's
`κ₀ = log₂ M / (floor(log₂ qmin) · |P|) + 2D / qmin`.

## Main ArkLib Touchpoints

- [`ExponentLift.lean`](../../../ArkLib/Commitments/Functional/BitZ/ExponentLift.lean) owns
  the bit-factor identity and its general-ring and finite-field converses.
- [`CrtVariant.lean`](../../../ArkLib/Commitments/Functional/BitZ/CrtVariant.lean) relaxes the
  no-overflow bound by a second grand product modulo `ℓ₁` and the Chinese remainder theorem.
- [`Round1.lean`](../../../ArkLib/Commitments/Functional/BitZ/Round1.lean) owns the claim
  polynomial, honest-message bound, reduction at a sampled point, and fixed-witness error
  bounds. Lifts along the canonical map are supplied pointwise; the map is an arbitrary ring hom.
- [`Round2.lean`](../../../ArkLib/Commitments/Functional/BitZ/Round2.lean) owns the deterministic
  implication from the grand products and verifier check to the reduced tensor claim.
- [`OutOfDomain.lean`](../../../ArkLib/Commitments/Functional/BitZ/OutOfDomain.lean) instantiates
  the existing polynomial point-collision bounds with `LinearMvExtension.powAlgHom`.
- [`Bitification.lean`](../../../ArkLib/Commitments/Functional/BitZ/Bitification.lean) owns the
  standard bitification matrix, its closure, the explicit bitified weights and the equivalence of
  the original and bitified claims; `Matrix/DotProduct.lean` supplies the ring-homomorphism step.
- [`FixedWitnessError.lean`](../../../ArkLib/Commitments/Functional/BitZ/FixedWitnessError.lean)
  joins Rounds 1 and 2: the verifier's Round 2 check (range and weighted sum), the grand-product
  claim about the bit matrix, the event that some message passes the check and satisfies the claim,
  and the bound on that event.
  [`BitifiedClaim.lean`](../../../ArkLib/Commitments/Functional/BitZ/BitifiedClaim.lean) applies
  it to the bitified claim and records the tensor decomposition of the bitified weights.
  [`HonestMessages.lean`](../../../ArkLib/Commitments/Functional/BitZ/HonestMessages.lean)
  shows that the honest second message passes the check of Round 2 and satisfies the grand-product
  claim against the honest first message, and identifies the honest first message of a bitified
  claim with the original claim.
- [`PrimeFingerprint.lean`](../../../ArkLib/Data/MvPolynomial/PrimeFingerprint.lean) contains
  counting bounds without a sampler dependency;
  [`PrimeFingerprintProbability.lean`](../../../ArkLib/Data/MvPolynomial/PrimeFingerprintProbability.lean)
  supplies the sampling bridge. See the fingerprinting provenance in [CHA24](CHA24.md).
- [`LinearMvExtension.lean`](../../../ArkLib/Data/MvPolynomial/LinearMvExtension.lean) owns
  coefficient recovery, nonvanishing and injectivity of `powAlgHom` on multilinear polynomials.
- [`CoeffBound.lean`](../../../ArkLib/ToMathlib/MvPolynomial/CoeffBound.lean) bounds coefficients
  of integer-polynomial products using the existing `Finsupp.degreeLEFinset` monomial count.
  [`Nat/BitSum.lean`](../../../ArkLib/Data/Nat/BitSum.lean) and
  [`Matrix/DotProduct.lean`](../../../ArkLib/Data/Matrix/DotProduct.lean) own the range and injectivity
  of binary encoding (`Nat.eq_of_sum_pow_two_mul_eq`) and the tensor-pairing rearrangement.

Acceptance clients under
[`ArkLibTest/Commitments/Functional/BitZ/`](../../../ArkLibTest/Commitments/Functional/BitZ/)
exercise the range hypotheses and their failure at the overflow boundary, the necessity of the CRT
variant's range check, second grand product, coprimality and bounds, round bounds, semiring
injectivity, the OOD theorem applied to CompPoly evaluation tables, and the bitification
range at `2^B` with executable runs of the matrix, digits and weights, the semiring case
`S = R = ℕ`, the Round 2 check and the grand-product claim run separately on explicit polynomials,
the check alone accepting where the bound needs the claim, the necessity of the overflow hypothesis,
and the nontrivial error `2/11` for the fixed-witness bound, also for every vector of bits when the
original claim has no solution in `boundedCombos`. The honest messages run through the check and
the claim with a tampered message and a non-bit matrix as controls, on the data where the overflow
hypothesis fails, at the generality of the theorems, and for the bits of a witness with bounded
digits. The separate
[sampler regression](../../../ArkLibTest/Data/MvPolynomial/PrimeFingerprintProbability.lean)
distinguishes the intended distribution from uniform sampling over all prime/point pairs.
The clients pin headline theorem dependencies to `propext`, `Classical.choice` and `Quot.sound`.

## Generalizations and Conventions

- The paper uses a binary field. The exponent identity works in any commutative ring; its
  converse uses the element's order. The finite-field specialization accepts a generator of
  `Fˣ`. Round 2's target ring can be `ℤ`, covering Remark 4.5.
- The no-overflow condition `ℓ₁ · (q - 1) < |F| - 1` is sufficient and weaker than the paper's
  bound using `ℓ₁ · max P`. The inequality must be strict.
- The CRT variant is stated for one column over any commutative ring, with `orderOf` in place of
  `|F| - 1`. It needs `ℓ₁` coprime to the order (automatic for a power of two in characteristic
  `2`), `ℓ₁² < ord`, a target below `ℓ₁ · ord`, and the quotient `a < ℓ₁` that the verifier
  range-checks. The target bound follows from the Round 2 range check `μⱼ ≤ ℓ₁ · (q - 1)` with
  `q - 1 ≤ |F| - 2`, which `max P < |F| - 1` and the relaxed conditions for skipping Round 1
  give. Acceptance examples show that each of these four conditions and the second grand product
  is needed, the bound `ℓ₁² < ord` already at `ord = ℓ₁² - 1`.
- The `Nat.log` fingerprint bound is an integer floor and is stronger than the paper's real-log
  expression. The `_logb` counting variants expose the paper's `κ₀` expression. Empty prime sets
  are permitted by counting; sampling requires a nonempty sample type.
- Sample `q` uniformly from `P`, then `α` uniformly from `Fin k → ZMod q`. Uniform sampling over
  all dependent pairs instead weights `q` by `q^k` and changes the distribution.
- `powAlgHom` substitutes `Xᵢ ↦ X^(2^i)` with zero-based indices. Multilinearity prevents exponent
  collisions, giving coefficient recovery and injectivity over a commutative semiring.
  At `r` variables the univariate degree is at most `2^r - 1 = ℓ/ν - 1`.
- The OOD challenge is uniform over all of `F`. Lemma B.2's choose-two bound implies Theorem
  B.1's coarser `Lδ²` bound. The polynomial candidate set is fixed before this challenge.
- A packed vector supplies the Boolean-cube **values** of its MLE. Use CompPoly's existing
  `CMlPolynomialEval.eval_eq_MvPolynomial_MLE` bridge when passing computational tables to the
  polynomial theorem; do not treat those entries as a coefficient vector.
- The bitification matrix has columns indexed by `(i, k, j)`, as `bits(f)` in equation (46). The
  digits of a coefficient `h` determine it only below `2^B`, which is the range of the bounded set.
  The algebra needs no subtraction, so it holds over commutative semirings.
- The family `γ` plays the role of the monomials of total degree `< D`. Indexing it by exponent
  tuples gives the bounded set of §3.1; indexing it by the distinct monomials gives the set
  recalled in §4.5. The two can differ when two tuples give the same element, since listing an
  element twice can enlarge the set.
- `Round2Check` is the verifier's check of Round 2: the range and the weighted sum (39). It reads
  only public data and the messages, and its lifts must be executable polynomials.
  `GrandProductClaim` is the claim (40) about the bit matrix, which Phase 3 hands to the
  grand-product reduction `Π_red` as the instance (41), so the verifier does not evaluate it.
  `Round2Satisfiable` quantifies over all second messages, so it is a mathematical event.

## Open Formalization Gaps

- Construction 4.13 and Theorem 4.15: the state function and extractor `f_w = L · w` of Appendix
  B.1, and the further tensor split of the vector of powers of two in Remark 4.14, which has no
  consumer yet.
- Using the CRT variant in place of the no-overflow hypothesis of Round 2, with the relaxed prime
  bound `max P < |F| - 1` and the correspondingly relaxed conditions for skipping Round 1. The
  tensor-product shortcut for the reduced weights, which needs
  `2 · (ℓ₁² + 1) · ℓ₁ < |F| - 1`, is not formalized.
- Source/target relations, named interaction verifiers, rejection behavior, honest execution,
  the knowledge-state function and extractor for Construction 4.4.
- The transition from a fixed witness to an existential witness. Unique decoding, or OOD
  separation together with the prover's OOD answer, must fix the candidate before the later
  prime/point challenge. The OOD polynomial bound leaves code-list cardinality and injective
  encoding/packing as explicit obligations.
- Composition with the grand-product reduction and the opening protocol, retaining the round
  errors in order: `κ_OOD` when Round 0 runs, then `κ₀`, then the deterministic Round 2 step and
  downstream protocol errors.
- A uniform global error bound across admissible public inputs. The paper's initial
  `θ(P, M, ℓ)` and `κ₀` depend on the public input through the lift bounds.

## Source Access

- [Public ePrint paper and revision history](https://eprint.iacr.org/2026/2141)
- [Source metadata](../sources/BGKLSW26/metadata.yml)
- [Repository bibliography](../../../blueprint/src/references.bib)

## Computability audit

The supporting theorems do not yet constitute an executable BitZ protocol. The cleanup audits
ordinary callers outside `noncomputable section`, and records these results (ratings follow
[make-computable](../../skills/make-computable.md)):

| Declaration | Kind / rating | Status and evidence or blocker |
| --- | --- | --- |
| `LinearMvExtension.bitExpo` | Leaf / 2 | Executable after replacing classical support filtering with a decidable Boolean filter. Its existing pointwise theorem still specifies every bit; three-bit encoding of `5` runs as `[1, 0, 1]`. |
| `LinearMvExtension.bitsValue` | Leaf / 1 | Already executable; the blanket noncomputable section is removed. The encoding of `5` evaluates back to `5`. |
| `MvPolynomial.modPointSample` | Leaf / 1 | Redundant marker removed. Deterministic oracle endpoints at modulus `3` run as `[0, 0]` and `[2, 2]`. The probability theorem independently certifies uniformity. |
| `BitZ.reduceAt` | Leaf / 2 | Executable fused `eval₂Hom`; `reduceAt_apply` proves agreement with mapping then evaluating. Runtime cases evaluate `3X` at `4` and `0` modulo `5` to `2` and `0`, and at `-2` over `ZMod 0` to `-6`. |
| `LinearMvExtension.linearMvExtension`, `linearMvExtensionLMap` | Architectural / 8 | Mathematical views use Mathlib's noncomputable polynomial addition. An executable conversion needs a computational polynomial representation and an agreement bridge. |
| `LinearMvExtension.partialEval` | Architectural / 8 | Its polynomial-valued substitution uses noncomputable Mathlib constructors. Use a computational representation for an executable implementation. |
| `LinearMvExtension.powAlgHom`, `powContraction` | Architectural / 8 | Mathematical substitution uses Mathlib's noncomputable `Polynomial` semiring instance. A computational representation and bridge are needed for an algorithm. |
| `BitZ.claimPoly` | Architectural / 8 | Mathematical error polynomial uses noncomputable polynomial ring operations; it is a proof object, not the prover implementation. |
| `MvPolynomial.zeroCountMod` | Architectural / 9 | `Nat.card` of roots permits `q = 0` and an infinite integer domain. Finite enumeration would need a positive modulus and a separate computational API. |
| `BitZ.collisionSet` | No gap | Its existing finite filter generates code from the supplied field, finite enumeration and decidable equality. |
| `BitZ.bitMatrix`, `BitZ.bitWeights` | No gap | Executable (`Matrix.of` with a decidable index test, and pointwise products). The test runs them on concrete data: `L` applied to the digits of coefficients `((5, 3), (7, 0))` with `γ = (1, 10)` evaluates to `(35, 7)`, and a weight over `ZMod 5` evaluates to `2`. |
| `BitZ.coeffBits` | No gap | Executable through CompPoly's `Nat.getBit`; the digits of `5` and `3` run as `[1, 0, 1]` and `[1, 1, 0]`. At the boundary `h = 2^B` the digits vanish, so the agreement theorem requires `h < 2^B`. |
| `BitZ.boundedCombos` | No gap (specification) | A `Set` of an arbitrary ring `S`: membership has no decision procedure without a representation of `S`. A member carries its coefficient vector as data, which is what `coeffBits` consumes. |
| `BitZ.Round2Check`, `BitZ.GrandProductClaim` | Leaf / 1 | Decidable through instances (the second over a field with decidable equality). With explicit constant polynomials as lifts they run: the message `0` passes both, and each other case fails exactly one condition (grand product, range, weighted sum). |
| `BitZ.Round2Satisfiable` | Architectural / 8 | An existential over all second messages, so a mathematical event; its executable parts are `Round2Check` and `GrandProductClaim`. |
| `BitZ.honestRound2Message` | Leaf / 1 | Executable given executable lifts: for lifts `(1, 2)` of constant polynomials, bits `(1, 1)` and `q = 3` it runs as `[3]`, and the check and the claim accept it. |
| `BitZ.honestMessage` | Architectural / 8 | Uses Mathlib's noncomputable polynomial multiplication and sum; it is the proof object for the verifier's bounds, not the prover implementation. An executable prover needs a computational polynomial representation and an agreement bridge. |

Runtime checks live in the existing Round 1/2, fingerprint-probability, bitification,
fixed-witness error and honest-message acceptance modules.
The future protocol implementation must use executable representations (including the existing
CompPoly MLE APIs where appropriate), carry sampler data explicitly, and prove agreement with
these mathematical views. An abstract nonempty finite prime set alone does not supply an
executable choice of a prime; callers should provide an executable `SampleableType` instance.
None of the architectural entries is a claim of completed protocol implementation.
