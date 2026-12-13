---
kind: paper
bibkey: CWYZ26
title: "Affine Combiners for {Reed--Solomon} Proximity Gaps"
year: 2026
bib_source: blueprint/src/references.bib
canonical_url: https://eprint.iacr.org/2026/2863
source_metadata: ../sources/CWYZ26/metadata.yml
status: seeded
related_modules:
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Separation.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Probability.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/RationalPair.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LineEvaluation.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/PersistenceDescent.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Interpolation.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/InterpolationParams.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LineRoots.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FrobeniusFactor.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/TaylorChart.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/ChartIncidence.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/ExceptionalCount.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Theorem.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/EqualDegree.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/EqualDegreeSampling.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Computable.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/SubspaceSeparation.lean
  - ArkLib/Data/CodingTheory/ReedMuller/Grid.lean
  - ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Basic.lean
  - ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Probability.lean
  - ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Separation.lean
  - ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/RationalPair.lean
  - ArkLib/ToMathlib/FieldTheory/Finite/TracePolynomial.lean
  - ArkLib/Data/CodingTheory/ReedMuller/PellikaanWu.lean
  - ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/PellikaanWu.lean
  - ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Persistent.lean
  - ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/PersistenceDescent.lean
  - ArkLib/ToMathlib/Polynomial/DegreeLEFunctionals.lean
  - ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/TraceChart.lean
  - ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/NonpersistentCount.lean
  - ArkLib/Data/CodingTheory/ReedMuller/AffineCombiner/Theorem.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/TaylorSeries.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Interleaved.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/InterleavedSampling.lean
  - ArkLib/ToMathlib/Algebra/Polynomial/Pack.lean
  - ArkLib/ToMathlib/FieldTheory/Finite/Extension.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaims.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaimsSampling.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LinearClaimsExact.lean
  - ArkLib/ToMathlib/Finset/AffineZeros.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingRound.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Folding.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingSampling.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FoldingComputable.lean
  - ArkLib/ToMathlib/Finset/TripleCount.lean
  - ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/EqualDegreeTheorem.lean
---

# CWYZ26

## At A Glance

Fix a domain `D ⊆ Fq` of size `n` and an integer output degree bound `1 ≤ d < n`.
The affine combiner samples `α, β` independently and uniformly and forms `f(x) + (α + βx) g(x)`.
Its witnesses have degrees at most `d` and below `d`, so their combination has degree at most `d`.

Set `ρ = d/n` and `A = ⌈(√ρ + η)n⌉`.
If `0 < η < 1 - √ρ` and `nη² ≥ 4/ρ`, Theorem 1.1 bounds the error with one lost agreement by
`4/(ηq) + 2¹⁴ n²/(ρ³ η¹⁰ q²)`.
This bound holds for every such domain in every finite field of size `q ≥ n`.
Theorem 1.1 is formalized by `ReedSolomon.affineMcaError_le`.
Theorem 7.1 is formalized by `ReedMuller.affineMcaError_le`.

For fixed `ρ, η` in that range and sufficiently large `n`, scalar combiners have error
`Ω_{ρ,η}(n/q)` at the same threshold and loss.
For `q ≥ n²`, the affine bound is `O_{ρ,η}(1/q)`, giving an improvement by a factor of `Ω_{ρ,η}(n)`.
Proposition 6.2 also shows that affine combiners have error `Ω_{ρ,η}(n/q)` when no agreement
loss is allowed.

All statement numbers refer to the **13 November 2026 ePrint revision**.

## What ArkLib Uses From This Paper

Here `n = Fintype.card ι` and `q = Fintype.card F`, with `domain : ι ↪ F`.
When the domain lies in the challenge field, the embedding implies `n ≤ q`. For subfield
challenges in `K`, the counts use `q = |K|`.

| Paper statement | Lean interface | Scope |
| --- | --- | --- |
| Section 1.1, Definition 3.1, and the definition of `ε_sc` at the start of Section 6 | `ReedSolomon.combinedWord`, `ReedSolomon.affineMultiplier`, `ReedSolomon.agreementLoss`, `ReedSolomon.IsLossWitness`, `ReedSolomon.IsAffineExceptional`, `ReedSolomon.IsScalarExceptional`, `ReedSolomon.affineMcaError`, `ReedSolomon.scalarMcaError` | The errors are suprema over received word pairs of the uniform probability that some candidate is exceptional. Definition 3.1 is the affine predicate at loss `s = 1`. Section 1.1 defines the affine error. Section 6 defines the scalar error with a uniform scalar challenge `α` and witness degrees at most `d`. |
| Proposition 6.1 | `ReedSolomon.exactZeroChallenges`, `ReedSolomon.isScalarExceptional_of_forall_card_lt`, `ReedSolomon.le_scalarMcaError_of_forall_card_lt`, `ReedSolomon.exists_words_forall_isScalarExceptional_zero`, `ReedSolomon.le_scalarMcaError_of_degree_add_loss_add_one_lt` | For `d + s + 1 < A ≤ n`, words `f, g` exist such that no polynomial of degree at most `d` agrees with `g` on `A - s` points. Every challenge `α` with exactly `A` zeros of `f + α g` makes the zero candidate scalar exceptional, and at least `1 + ⌊(n - A)/(s + 1)⌋` challenges have exactly `A` zeros. For any such far `g`, the error is at least `Pr_α[\|S_α(0)\| = A]`, the middle inequality of (6.1). The bound `(1 + ⌊(n - A)/(s + 1)⌋)/q` is a corollary. |
| Proposition 6.2 | `ReedSolomon.le_affineMcaError_zero_loss`, `ReedSolomon.le_affineMcaError_zero_loss_div_two` | For `d < A ≤ n`, the affine error at loss zero is at least `(n - A + 1)(q - 1)/q²`, hence at least `(n - A + 1)/(2q)`. The paper assumes `d + 1 < A`. Lean also covers `A = d + 1`, where a witness of degree below `d` still vanishes on `A - 1 ≥ d` points. |
| Lemma 4.4 | `ReedSolomon.card_isAffineExceptional_add_mul_map_le`, `ReedSolomon.card_ratFunc_combination_map_le`, `ReedSolomon.card_isAffineExceptional_ratFunc_map_le` | At loss one, a polynomial pair within the witness degree bounds gives at most `n choose 2` exceptional challenges. A rational pair outside those bounds has at most `q` compatible challenges, even without requiring exceptionality. Every rational pair gives at most `max q (n choose 2)` exceptional challenges. The counts take challenges from a finite type `K` through `φ : K ↪ E`, so from any finite subset of `E`, with `q = \|K\|`; a subfield is the main example, and the identity gives the paper's statement. |
| Lemma 4.5 | `ReedSolomon.affinePersistenceSet`, `ReedSolomon.IsAffinePersistent`, `ReedSolomon.card_isAffineExceptional_persistent_map_le` | The count is at most `⌊n (B - d - 1)/(B² - n(d + 1))⌋₊ · max q (n choose 2)` under `n(d + 1) < B²`, where `⌊·⌋₊` is the natural floor (the floor clamped at zero). The paper states the lemma with the real factor `ℓ`, and (4.13) uses its floor. The number of rational pairs is a natural number, so the same argument gives the natural floor. It agrees with the floor in (4.13) when `B ≥ d + 1`; when `B < d + 1`, `B > n` and no candidate is persistent. It covers all persistent exceptional challenges at loss one. The paper first removes its excluded set `E`. Challenges come from a finite type `K` through `φ : K ↪ E`, with `q = \|K\|`. |
| Claim 4.8, case `c > B` | `ReedSolomon.exists_lineRatioWitness_of_map`, `ReedSolomon.isAffinePersistent_of_commonAgreement`, `Matrix.exists_mulVec_eq_zero_apply_ne_zero_of_map` | A persistence proof using the chart can construct a pair over an extension field. Linear algebra descends the identities `H(x) = L(x)g(x)` to `F_q`, with `L` a nonzero polynomial. The denominator can vanish at an agreement point. Common agreement on `B + 1` points gives persistence at `B`, since `L` has at most one root. |
| Lemma 4.2 | `ReedSolomon.IsMultiplierInterpolant`, `ReedSolomon.exists_isMultiplierInterpolant`, `ReedSolomon.exists_isAffineInterpolant`, `ReedSolomon.pow_dvd_aeval_of_affineWeight_le`, `ReedSolomon.IsMultiplierInterpolant.vanish_affineMultiplier` | The interpolant exists once the unknowns outnumber the constraints. With `A ≤ n` it also has `1 ≤ deg_Z Q`, as in the paper; the `e = 1` form carries both conclusions. The bound `A ≤ n` does not follow from the surplus: an empty domain with `M = 0` and `D < mA` meets it. The later count does not use the `Z`-degree conclusion. |
| Lemma 4.2, inequality (4.5), §4.1 parameters, and Appendix A "Interpolation" | `ReedSolomon.AffineParams`, `ReedSolomon.AffineParams.surplus`, `ReedSolomon.mul_card_constraintSupport_lt_card_monomialSupport_iff`, `ReedSolomon.AffineParams.ceil_add_mul_yzBudget_le`, `ReedSolomon.AffineParams.mul_yzBudget_le`, `ReedSolomon.AffineParams.bounds` | Stated for a multiplier degree `e`. Reed–Solomon is `e = 1`, and Reed–Muller is `e = n / q₀` with univariate degree `ρ n`. The standing condition is `e · 4 / ρ ≤ n η²`, which is `q₀ η² ≥ 4 / ρ` for Reed–Muller, together with `1 ≤ d < n`, `1 ≤ e` and `0 < η < 1 - √ρ`. The formal surplus sums constraints over all `s < m`, whereas (4.5) stops at `min(m - 1, M)`. At `e = 1`, for `1 ≤ d ≤ n` and `M` from (4.1), `mul_card_constraintSupport_lt_card_monomialSupport_iff` proves them equivalent. The key step is the paper's `e D ≤ m A - U`. The bounds give `3 ≤ m`, `e D ≤ m A`, `A ≤ n`, `d + e < B`, `B + e < A` and `n / (A - B - e + 1) ≤ 2 / η`. |
| Lemma 4.3, first condition | `ReedSolomon.affineNested`, `ReedSolomon.multiplierEval_eq_nested`, `ReedSolomon.card_filter_multiplierEval_eq_zero_le` | A nonzero `G` free of `Z` vanishes on at most `deg_Y G` multipliers of a family injective on a finite challenge set. Reed–Solomon uses the lines `α + β X`. |
| Lemma 4.3, second condition | `ReedSolomon.affineDiscriminant`, `ReedSolomon.affineDiscriminant_ne_zero`, `ReedSolomon.natDegree_affineDiscriminant_le`, `ReedSolomon.multiplierEval_pderiv_ne_zero` | The `Z`-discriminant is a resultant with declared degrees. It stays valid when the line makes the leading `Z`-coefficient vanish. Its `Y`-degree is at most `h (h - 1)`. The simple-root statement needs `0 < deg_Z R`. |
| Section 4, factorization: `Q_i(X^s, Y^s, Z) = R_i^s` | `ReedSolomon.exists_frobeniusFactor`, `ReedSolomon.map_affineMultiplier` | Over a perfect field of exponential characteristic `p`. The exponent is `s = p^r ≤ deg_Z Q`, and `R` keeps the `(Y, Z)`-degree bound. A root along a multiplier `L` gives a root along `L` with `s`-th-rooted coefficients. For a line this is `α^{1/s} + β^{1/s} X`. |
| Lemma 3.11, coefficients and polynomial-root case | `ReedSolomon.chartCoefficient`, `ReedSolomon.chartNumerator`, `ReedSolomon.chartPolynomial_point`, `ReedSolomon.totalDegree_chartNumerator_le` | At a center with nonzero separant, polynomial roots are reconstructed from the rational Taylor coefficients. The numerator bound is `1 + τ(h - 1)` for `2l - 1 ≤ τ`, where `h` is any upper bound on the `(Y, Z)`-degree. The multiplier is any linear family `∑ⱼ aⱼ θⱼ`, with `θ : κ → E[X]`. Reed–Solomon is the family `(1, X)`. |
| Lemma 3.11, existence and uniqueness | `ReedSolomon.affineSeriesEquation`, `ReedSolomon.existsUnique_powerSeries_root`, `PowerSeries.existsUnique_constantCoeff_eq_and_eval_eq_zero`, `IsAdicComplete.exists_isRoot_sub_mem`, `IsAdicComplete.existsUnique_isRoot_sub_mem` | Over any field, a simple root `z` lifts to a unique series `z + E(W)` with `E(0) = 0`, where `W = X - t₀`. The equation `R(t₀ + W, α + β(t₀ + W), U)` is a polynomial over `K⟦W⟧`. The lift uses Hensel's lemma without monicity in an adically complete ring. Only the lines `α + βX`, the family `(1, X)`, are covered; Appendix A applies the lemma to general families `θ`, which is open. |
| Lemma 3.11, polynomial roots and (3.5) | `ReedSolomon.coe_taylor_eq_C_add_of_multiplierEval_eq_zero`, `ReedSolomon.coeff_eq_chartNumerator_div_of_constantCoeff_eq_zero`, `ReedSolomon.coeff_C_add_eq_chartCoefficient` | A polynomial root `P` with `P(t₀) = z` has Taylor expansion `z + E` at `t₀`. For `j ≥ 1`, `[W^j] E = N_j(α, β, z) / S(α, β, z)^(2j - 1)` with numerator defined by `ReedSolomon.chartNumerator`. Both hold for any root `E` with `E(0) = 0`. As in the previous row, only the lines `α + βX` are covered. |
| Claims 4.8 and 4.9, Lemma 4.7 for one factor | `ReedSolomon.card_le_of_regular_chartPoints`, `ReedSolomon.exists_chartExcluded_finset_card_le`, `ReedSolomon.exists_affineNonpersistent_finset_card_le` | The incidence bound is `h (n · 2 s d h / (A - B - e + 1))^(card κ)`, with natural-number subtraction. Appendix A uses `card κ = k + 1`, `e = n/q₀` and `d = ρn`. The high cuts add no degree factor. Hypotheses: `1 ≤ d`, `1 ≤ s`, `1 ≤ B + e ≤ A ≤ n`, and targets of degree at most `s`. The conclusion is membership in the excluded set at some regular center. |
| Claim 4.9, chart map and hypersurface | `ReedSolomon.chartPolynomial`, `ReedSolomon.totalDegree_chartEquation_le` | The chart coordinates are `(y₀, a)` with `a : κ → E`; for Reed–Solomon they are `(y₀, a, b)`. The hypersurface has degree at most `h`. The agreement cuts are those of the Appendix A row below, with degree at most `2sdh` for `s = p^r` and positive `d`. |
| Claim 4.8, case `c > B` (Appendix A: `c > B + n/q₀ - 1`), in the chart | `ReedSolomon.SeparatesDegree`, `ReedSolomon.separatesDegree_leval`, `ReedSolomon.chartExcluded`, `ReedSolomon.mem_chartExcluded`, `ReedSolomon.eq_of_separatesDegree`, `ReedSolomon.regularLocus_subset_chartExcluded` | Generic over a family `θ : κ → E[X]`, functionals `Λᵢ`, targets in the challenge coordinates and a list of high cuts. A positive-dimensional prime with `B + e` agreement cuts and every high cut has infinitely many regular points. Two of them lie on different challenges once the functionals determine polynomials of degree at most `d` from `B + e` positions. `e` is `1` for Reed–Solomon and `n/q₀` for Reed–Muller. |
| Claim 4.8, case `c > B`, Reed–Solomon descent | `ReedSolomon.affineChartTarget`, `ReedSolomon.totalDegree_affineChartTarget_le`, `ReedSolomon.eval_map_eq_aeval_affineChartTarget_iff`, `ReedSolomon.isAffinePersistent_of_mem_chartExcluded` | The case `θ = (1, X)`, `e = 1`, with evaluations at the positions and no high cuts. The second triple lives over the algebraic closure, and the descent gives persistence over `F_q`. |
| Lemma 4.1, without the numerics | `ReedSolomon.exists_factorRoots_finset_card_le`, `ReedSolomon.exists_interpolantRoots_finset_card_le`, `ReedSolomon.exists_finset_card_le_forall_isAffinePersistent_of_interpolant`, `ReedSolomon.exists_affineExceptional_finset_card_le_of_interpolant` | Generic over an algebraically closed `E` and a finite challenge type with injective multipliers. For each Frobenius exponent, the Frobenius root of each multiplier is assumed to be a family multiplier in chart coordinates. Each code supplies the step from an excluded chart point to its own persistence. The bound is `D² + (2 d M n / (A - B - e + 1))^(card κ) D^(card κ + 1)`, which covers the excluded and nonpersistent parts of Lemma 4.1. Reed–Solomon adds its persistent set and gets `D² + 4 d² M² D³ (n / (A - B))²` beyond it. Under `1 ≤ d ≤ B < A ≤ n`, outside that many challenges every exceptional candidate is persistent. |
| Theorem 4.10 | `ReedSolomon.affineMcaError_le_of_sum_lt`, `ReedSolomon.exists_affineExceptional_finset_card_le_of_interpolation`, `ReedSolomon.affineMcaError_le_of_interpolation`, `ReedSolomon.exists_affineExceptional_finset_card_map_le_of_interpolation` | For `1 ≤ d < n`, `0 < η < 1 - √ρ`, and budgets satisfying the full-constraint surplus described above, with `n (d + 1) < B²`. `AffineParams.surplus` establishes it for the paper's parameter choice. These statements take `M` as a free parameter. `affineMcaError_le_of_sum_lt` takes the paper's hypotheses instead: `M` from (4.1), `M ≥ 1`, and (4.5). The Johnson factor is the floor `⌊n (B - d - 1) / (B² - n (d + 1))⌋`, as in (4.13), computed with natural-number division. The mapped count uses `q = \|K\|`. |
| Theorem 1.1 | `ReedSolomon.exists_affineExceptional_finset_card_le`, `ReedSolomon.affineMcaError_le` | The paper's hypotheses `1 ≤ d < n`, `0 < η < 1 - √ρ` and `4 / ρ ≤ n η²`, and its bound `4 / (η q) + 2¹⁴ n² / (ρ³ η¹⁰ q²)`. The count `exists_affineExceptional_finset_card_le` and its map form `exists_affineExceptional_finset_card_map_le` are Lemma 4.1 with its constants `4 q / η + 2¹⁴ n² / (ρ³ η¹⁰)`. |
| Theorem 5.1, first inequality of (5.4) | `ReedSolomon.equalDegreeWord`, `ReedSolomon.IsEqualDegreeExceptional`, `ReedSolomon.equalDegreeMcaError`, `ReedSolomon.equalDegreeMcaError_le_affineMcaError_add`, `Finset.card_filter_triples_le_of_imp_or` | For loss one and `nd < (A - 1)²`, the error is at most the affine error plus `ℓ₀/q`, with the rounded-down Johnson bound `ℓ₀ = ⌊n(A - 1 - d)/((A - 1)² - nd)⌋`. The triple count outside the bad first challenges is shared with (5.5). |
| Proposition 6.3 | `ReedSolomon.le_scalarMcaError_of_addSubgroup` | In characteristic two, let the domain be an additive subgroup of size `n = 2^k`. For `d = n/4`, `A ≤ 9n/16`, and `s < 3n/16`, the scalar error is at least `(n - 8)/q`. The paper's `n ≥ 16` is not needed, since the bound is zero for `n ≤ 8`. |
| Section 7, bound (7.1) on a hyperplane | `ReedMuller.card_grid_inter_hyperplane_le` | A hyperplane `a · x = b` with `a ≠ 0` contains at most `n / q₀` points of the grid `K₀ᵏ`. The proof applies the grid Schwartz–Zippel bound at total degree one. |
| Section 7, after (7.1), affinely independent points | `ReedMuller.exists_subset_card_eq_forall_add_dotProduct_eq_zero`, `ReedMuller.eq_zero_of_forall_mem_add_dotProduct_eq_zero` | More than `n / q₀` grid points contain `k + 1` points on which only the zero affine form vanishes. This is the form Lemma A.1 uses. |
| Schwartz–Zippel on the grid | `ReedMuller.card_grid_eval_eq_zero_le` | A nonzero polynomial of total degree `D` has at most `D q₀ᵏ⁻¹` zeros on the grid. |
| Section 7, the Reed–Muller error `εRM` | `ReedMuller.affineMultiplier`, `ReedMuller.combinedWord`, `ReedMuller.agreementSet`, `ReedMuller.agreementLoss`, `ReedMuller.IsAffineExceptional`, `ReedMuller.affineMcaError`, `ReedMuller.affineMcaError_eq_iSup_prob` | Words on the grid `K₀ᵏ`, challenges `α ∈ F^{k+1}` and the multiplier `α₀ + Σ αᵢXᵢ`. The second witness is admissible when it is zero or has total degree below `d`. |
| Section 7, the exponent `k` cannot be improved | `ReedMuller.le_affineMcaError_of_add_two_le` | For `1 ≤ k`, `d + 2 ≤ q₀` and `A ≤ n`, the error at loss `n / q₀` is at least `q⁻ᵏ`. The paper derives `d ≤ q₀ - 2` from Theorem 7.1. |
| Lemma A.1 | `ReedMuller.card_isAffineExceptional_add_mul_le`, `ReedMuller.card_fractionRing_combination_le`, `ReedMuller.card_isAffineExceptional_fractionRing_le` | At loss `n / q₀`, a polynomial pair obeying the witness degree bounds has at most `n choose (k + 1)` exceptional challenges. A rational pair outside those bounds has at most `q` compatible challenges. Every rational pair has at most `max q (n choose (k + 1))` exceptional challenges. |
| Appendix A, trace polynomials `ψᵢ(X) = Tr(γᵢX)` | `FiniteField.tracePolynomial`, `FiniteField.eval_tracePolynomial`, `FiniteField.natDegree_tracePolynomial`, `FiniteField.aeval_tracePolynomial_add` | Each `ψᵢ` is a polynomial of degree exactly `n/q₀ = q₀^(k-1)` when `γᵢ ≠ 0`. The API also proves additivity on algebras over `F_n`. |
| Appendix A, the bijection `ψ : F_n → F_q₀ᵏ` | `FiniteField.traceCoordinateEquiv`, `FiniteField.traceCoordinateEquiv_apply` | The map takes traces against the supplied basis `γ` and returns coordinates in its trace-dual basis. |
| Appendix A, the substitution `P ↦ P̃` | `ReedMuller.traceSubstitution`, `ReedMuller.natDegree_traceSubstitution_le`, `ReedMuller.eval_traceSubstitution`, `ReedMuller.injOn_traceSubstitution`, `ReedMuller.injOn_traceSubstitution_totalDegree_lt`, `ReedMuller.injOn_traceSubstitution_map`, `ReedMuller.injOn_traceSubstitution_map_totalDegree_lt` | `deg P̃ ≤ deg P · q₀^(k-1)`, which is `ρn` at `deg P = d`. `P̃(x) = P(ψ x)`. The substitution is injective on polynomials of degree below `q₀` in each variable, which contains the paper's total-degree case (`injOn_traceSubstitution_totalDegree_lt`). The `_map` forms say the same for polynomials over a subfield mapped into `F'`. |
| Appendix A, agreement and the multiplier `L̃_α` | `ReedMuller.card_polynomialAgreementSet_traceSubstitution`, `ReedMuller.natDegree_traceSubstitution_map_affineMultiplier_le`, `ReedMuller.traceSubstitution_map_affineMultiplier_injective` | `P` and `P̃` have the same number of agreements. `L̃_α` has degree at most `n/q₀`, and distinct `α` give distinct `L̃_α`. Words and polynomials over `F_q` are mapped into a common field `F'`. |
| Appendix A, the persistent count | `ReedMuller.IsAffinePersistent`, `ReedMuller.affinePersistenceSet`, `ReedMuller.card_isAffineExceptional_persistent_le` | Persistence uses `G = H/L_σ` with `σ ≠ 0` and `deg H ≤ d`, counting agreements off the zeros of `L_σ`. At most `ℓ · max{q, C(n, k+1)}` persistent challenges are exceptional, with `ℓ = n(B - (d+1)q₀^(k-1))/(B² - n(d+1)q₀^(k-1))`. This is the paper's `(a - b)/(a² - b)`. Hypotheses: `B > (d+1)n/q₀` and `b < a²`. |
| Appendix A, Claim 4.8 for `c > B + n/q₀ - 1` | `ReedMuller.exists_affineRatioWitness_of_map`, `ReedMuller.isAffinePersistent_of_commonAgreement` | A rational explanation over an extension field descends to `F_q`. Dropping the at most `n/q₀` zeros of `L_σ` on the grid, by (7.1), leaves `B` agreements, so the candidate is persistent. |
| Lemma 3.2 with fibers | `Finset.card_le_div_mul_of_fiber_card_le_of_inter_card_le`, `Finset.card_le_of_fiber_card_le_of_inter_card_le` | The Johnson bound times the fiber size. The first form takes the floor of the Johnson factor, in `ℕ`, and the Reed–Solomon persistent count uses it. The second form is real-valued, follows from the first, and the Reed–Muller persistent count uses it. |
| Appendix A, interpolation with weight `(1, n/q₀, ρn)` | `ReedSolomon.multiplierWeight`, `ReedSolomon.multiplierEval`, `ReedSolomon.natDegree_multiplierEval_le`, `ReedSolomon.IsMultiplierInterpolant`, `ReedSolomon.exists_isMultiplierInterpolant` | The multiplier degree is a parameter `e`. Reed–Muller takes `e = q₀^(k-1)`. The interpolant vanishes along every multiplier of degree at most `e`. The surplus condition is a cardinality hypothesis. |
| Appendix A, excluded coefficient vectors, ingredients of `#E ≤ D²` | `ReedSolomon.card_filter_multiplierEval_eq_zero_le`, `ReedSolomon.card_filter_affineDiscriminant_eq_zero_le` | Both counts hold for any family of multipliers injective on the challenges. |
| Appendix A, "The bound": parameter estimates and side conditions | `ReedSolomon.AffineParams.yzBudget_le_nine_div`, `ReedSolomon.AffineParams.mul_rootBudget_le`, `ReedSolomon.AffineParams.card_div_sub_le`, `ReedSolomon.AffineParams.card_mul_sub_div_sq_sub_le`, `ReedSolomon.AffineParams.add_lt_persistenceThreshold`, `ReedSolomon.AffineParams.card_mul_add_lt_sq`, `ReedSolomon.AffineParams.sixty_four_mul_lt`, `ReedSolomon.AffineParams.four_mul_le`, `ReedSolomon.sub_le_affinePersistenceThreshold` | `D ≤ 9 / (2 ρ η²)`, `ρ n M ≤ 3 n / η`, `v ≤ 2 / η`, `ℓ ≤ 4 / η` and `q₀ > 64` (as `64 e < n`). For a Reed–Muller code of degree `d₀`, the univariate degree is `d = d₀ e`. The side conditions `d + e < B` and `n (d + e) < B²` then read `(d₀ + 1) e < B` and `n (d₀ + 1) e < B²`. The formalization proves both side conditions directly. |
| Appendix A, "Nonpersistent": chart cuts for the multipliers `y + ∑ⱼ vⱼ θⱼ(W)` | `ReedSolomon.familyMultiplier`, `ReedSolomon.chartFunctionalCut`, `ReedSolomon.aeval_chartFunctionalCut`, `ReedSolomon.totalDegree_chartFunctionalCut_le`, `ReedSolomon.chartAgreementCut`, `ReedSolomon.aeval_chartAgreementCut`, `ReedSolomon.chartAgreementCut_eq_zero_iff`, `ReedSolomon.totalDegree_chartAgreementCut_le` | Appendix A uses the family `(1, θ₁, …, θ_k)` at the coefficient vector `(y, v)`. A cut applies any linear functional `Λ` to the reconstruction, cleared by `S^τ`. An agreement cut also subtracts a cleared target of degree at most `s`. Both have degree at most `2sdh` at `τ = 2sd - 1`. The high cuts carry the Appendix A condition that the reconstruction lies in the image of the trace substitution. |
| Appendix A, candidate transport `(α, P) ↦ (L̃_α, P̃)` | `ReedMuller.traceFamily`, `ReedMuller.familyMultiplier_traceFamily`, `ReedMuller.traceSubstitution_map_affineMultiplier_eq_familyMultiplier`, `ReedMuller.familyMultiplier_traceFamily_injective`, `ReedMuller.ncard_eval_traceSubstitution_eq`, `ReedMuller.multiplierEval_traceSubstitution_eq_zero` | The multiplier `L̃_α` is the family `(1, T_{b₁}, …, T_{bₖ})` at `α`. Agreement counts are preserved, and the interpolant vanishes along the transported pair. The statements are parametric in `L` and in its embedding into `E`. |
| Appendix A, "Nonpersistent": Frobenius roots and chart targets | `ReedMuller.map_familyMultiplier_traceFamily`, `ReedMuller.traceChartTarget`, `ReedMuller.totalDegree_traceChartTarget_le`, `ReedMuller.aeval_traceChartTarget` | The inverse Frobenius power maps the trace family to a trace family, with `κ = Fin (k + 1)`. |
| Appendix A, intersection with the image of `(α, P) ↦ (α, P̃)` | `Polynomial.exists_list_linearMap_of_le_degreeLE`, `ReedMuller.IsTraceImageCuts`, `ReedMuller.exists_isTraceImageCuts` | Among polynomials of degree at most `ρn`, the image is cut out by finitely many linear functionals. These are the high cuts of the generic count. |
| Appendix A, Claim 4.8 for Reed–Muller and the count `#N ≤ (2ρnMv)^(k+1) D^(k+2)` | `ReedMuller.isAffinePersistent_of_mem_chartExcluded`, `ReedMuller.exists_finset_card_le_isAffinePersistent`, `ReedSolomon.separatesDegree_leval` | Outside `D² + (2 d q₀^(k-1) M n / (A - B - q₀^(k-1) + 1))^(k+1) D^(k+2)` coefficient vectors, every candidate with `A` agreements is persistent. Hypotheses: `1 ≤ d`, `d q₀^(k-1) < B + q₀^(k-1) ≤ A`, and an interpolant over `E`. The paper's `B > (d + 1) n/q₀` gives `d q₀^(k-1) < B + q₀^(k-1)` for positive grid dimension. The reconstruction is determined by evaluation at `B + n/q₀` distinct points, and challenges are compared directly, not by Schwartz–Zippel. |
| Appendix A, Reed–Muller analogue of Theorem 4.10 | `ReedMuller.exists_affineExceptional_finset_card_le_of_interpolation`, `ReedMuller.affineMcaError_le_of_interpolation` | At most `D² + ℓ max{q, C(n, k+1)} + (2ρnMv)^(k+1) D^(k+2)` exceptional vectors, for any thresholds and budgets. Hypotheses: `1 ≤ d`, `(d + 1) q₀^(k-1) < B`, `n (d + 1) q₀^(k-1) < B²`, `B + q₀^(k-1) ≤ A`, and the surplus. The degree-`k` extension of `K₀` and its embedding are built inside the proof. |
| Appendix A, "The bound", numerics for general `k` | `ReedSolomon.affineCount_numerics_le` | `D² + (2dMv)^(k+1) D^(k+2) + 2n^(k+1)/η ≤ 2^(6k+8) n^(k+1)/(ρ^(k+2) η^(4k+6))` for `k ≥ 1`. Theorem 1.1 uses the case `k = 1`. |
| Theorem 7.1, bound (7.2) | `ReedMuller.exists_affineExceptional_finset_card_le`, `ReedMuller.affineMcaError_le` | The error at `A = ⌈(√ρ + η) n⌉` and loss `q₀^(k-1)` is at most `4/(η qᵏ) + 2^(6k+8) n^(k+1)/(ρ^(k+2) η^(4k+6) q^(k+1))`, with the paper's constant. Hypotheses: `1 ≤ d` for `ρ > 0`, `0 < η < 1 - √ρ` and `4/ρ ≤ q₀ η²`. `ρ < 1` is derived, and `k ≥ 1` is not assumed, since at `k = 0` the bound exceeds one. |
| Theorem 1.1 for base-field challenges, used in the proof of Theorem 5.2 | `ReedSolomon.exists_affineExceptional_finset_card_map_le` | Words over a finite field `E`, challenges from a finite type `K` through `φ : K ↪ E` (a subfield is the main example), and the same hypotheses. At most `4 \|K\| / η + 2¹⁴ n² / (ρ³ η¹⁰)` challenges in `K²` are exceptional. The domain lies in `E`, and no bound `n ≤ \|K\|` is needed. |
| Proof of Theorem 5.2, interleaved agreement and error | `ReedSolomon.interleavedAgreementSet`, `ReedSolomon.interleavedAgreementLoss`, `ReedSolomon.IsInterleavedAffineExceptional`, `ReedSolomon.interleavedAffineMcaError`, `ReedSolomon.interleavedAffineMcaError_eq_iSup_prob` | `t` rows share one challenge and one set of lost points. A point is lost once if any row's witness fails there. At `t = 1` every definition equals its affine-combiner counterpart. |
| Proof of Theorem 5.2, packing rows into `F_{q^t}` | `Polynomial.pack`, `Polynomial.degree_pack_le_iff`, `Polynomial.pack_injective`, `FiniteField.Extension.finBasis`, `ReedSolomon.IsInterleavedAffineExceptional.pack` | Rows are packed along a basis of the extension. An exceptional tuple packs to an exceptional word over the extension, with the same `d`, `A` and loss. |
| Proof of Theorem 5.2, bound (5.7) | `ReedSolomon.exists_interleavedAffineExceptional_finset_card_le`, `ReedSolomon.interleavedAffineMcaError_le` | Under the Theorem 1.1 hypotheses, the interleaved error is at most `4/(ηq) + 2¹⁴n²/(ρ³η¹⁰q²)`, with no factor of `t`. |
| Theorem 5.1, second inequality of (5.4) | `ReedSolomon.equalDegreeMcaError_le` | Under the Theorem 1.1 hypotheses at `A = ⌈(√ρ + η) n⌉`, the error is at most `(4/η + ℓ₀)/q + 2¹⁴ n²/(ρ³ η¹⁰ q²)`. The condition `nd < (A - 1)²` follows from them, as in the paper. |
| Theorem 5.1, (5.3), the claim holds for honest messages | `ReedSolomon.linearClaim`, `ReedSolomon.linearClaim_add_affineMultiplier_mul` | The combination identity holds for all polynomials, with no degree bound. |
| Theorem 5.1, first inequality of (5.5) | `ReedSolomon.LinearClaimInstance`, `ReedSolomon.IsLinearClaimExceptional`, `ReedSolomon.linearClaimMcaError`, `ReedSolomon.HasCorrectLinearClaims`, `ReedSolomon.linearClaimMcaError_le_affineMcaError_add`, `ReedSolomon.card_badEqualDegreeChallenges_add_card_mul_le` | For loss one and `nd < (A - 1)²`, the linear-claim error is at most the affine error plus `ℓ₀/q`. This improves the paper's `2ℓ₀/q`: each excluded first challenge gives a pair whose second polynomial has degree exactly `d`, the false pairs have degrees below `d`, and one Johnson list bounds both. The prover message is any function of `θ`, so every deterministic prover is covered. |
| Theorem 5.1, second inequality of (5.5) | `ReedSolomon.linearClaimMcaError_le` | The hypotheses of the second inequality of (5.4), with bound `(4/η + ℓ₀)/q + 2¹⁴ n²/(ρ³ η¹⁰ q²)`. The paper has `2ℓ₀` in place of `ℓ₀`. |
| Theorem 5.1, sampling form of (5.5) | `ReedSolomon.linearClaimMcaError_eq_iSup_prob`, `ReedSolomon.prob_isLinearClaimExceptional_le` | Native uniform sampling of `(θ, α, β)`. |
| Theorem 5.1 for `t` rows, (5.4) | `ReedSolomon.interleavedEqualDegreeMcaError_le_interleavedAffineMcaError_add`, `ReedSolomon.interleavedEqualDegreeMcaError_le`, `ReedSolomon.interleavedEqualDegreeMcaError_one` | For loss one and `nd < (A - 1)²`, the interleaved equal-degree error is at most the interleaved affine error plus `ℓ₀/q`. Under the Theorem 1.1 hypotheses this gives `(4/η + ℓ₀)/q + 2¹⁴ n²/(ρ³ η¹⁰ q²)` for any number `t` of rows. At `t = 1` the error equals the equal-degree error. |
| Theorem 5.2, row folding | `ReedSolomon.foldRoundWords`, `ReedSolomon.foldWords`, `ReedSolomon.foldPolynomials` | Rows are indexed from zero: Lean row `j` is the paper's `f_{j+1}`, so rows `2i` and `2i+1` are `f_{2i+1}` and `f_{2i+2}`. Challenge `c j` is round `j + 1`. |
| Theorem 5.2 | `ReedSolomon.IsFoldingExceptional`, `ReedSolomon.foldingMcaError`, `ReedSolomon.exists_foldPolynomials_eq_of_not_hasBadFoldingRound`, `ReedSolomon.foldingMcaError_le_mul`, `ReedSolomon.prob_isFoldingExceptional_le_mul` | If no round is bad, every `P` of degree at most `d + r` agreeing with the folded word on `A + r` points has witnesses of degree at most `d` that fold to `P` and lose at most `r` points. The probability of an exceptional folded candidate is at most `rε`, where `ε` bounds the `t`-row equal-degree error of every round. |

## Port Ledger

The units describe the port plan, including results without Lean declarations.
A unit is done when its declarations are on `main`.
A result described as formalized has a Lean implementation.
A linked PR identifies where the work was introduced.
A part of a unit is open when no Lean statement covers it.
A unit is deferred when the port plan postpones it.

| Unit | Paper | Content | Depends on | Status |
| --- | --- | --- | --- | --- |
| 1 | §1.1, Definition 3.1, Propositions 6.1–6.2 | Definitions and error lower bounds for scalar combiners with loss `s` and affine combiners without loss | — | definitions and error bounds done ([#1504](https://github.com/Verified-zkEVM/ArkLib/pull/1504)); Proposition 6.1 agreement and probability statements formalized in [#1518](https://github.com/Verified-zkEVM/ArkLib/pull/1518) |
| 2 | Lemmas 4.4–4.5 | Counts for one rational pair and for persistent exceptional challenges | 1 | done ([#1505](https://github.com/Verified-zkEVM/ArkLib/pull/1505)) |
| 3 | Theorem 5.1 | Equal-degree error `≤ εaff + ℓ₀/q` and linear-claim error `≤ εaff + 2ℓ₀/q` | 1 | first inequality of (5.4) done ([#1506](https://github.com/Verified-zkEVM/ArkLib/pull/1506)); explicit equal-degree bound and linear claims formalized in [#1521](https://github.com/Verified-zkEVM/ArkLib/pull/1521); linear-claim term improved to `ℓ₀/q` in [#1587](https://github.com/Verified-zkEVM/ArkLib/pull/1587) |
| 4 | Proposition 6.3 | Scalar lower bound with constant fractional loss on additive domains | 1 | done ([#1507](https://github.com/Verified-zkEVM/ArkLib/pull/1507)) |
| 5 | Lemma 4.2 | A nonzero trivariate interpolant of `(1,1,d)`-weighted degree below `mA`, `(Y, Z)`-degree at most `D` and `Z`-degree at most `M`, which vanishes after substitution. The proof imposes multiplicity `m` along each received line | 1 | construction done ([#1508](https://github.com/Verified-zkEVM/ArkLib/pull/1508)); multiplier degrees in [#1542](https://github.com/Verified-zkEVM/ArkLib/pull/1542) and positive Z-degree in [#1518](https://github.com/Verified-zkEVM/ArkLib/pull/1518) |
| 6 | Section 4 factorization and Lemma 4.3 | Frobenius normalization of each irreducible factor, line counts for the content free of `Z` and for the discriminant of each factor, and simple roots off the discriminant lines. No Lean statement bounds the excluded set `E` alone. The `D²` summand of the unit 9 count bounds the content and discriminant lines together | 5 | done ([#1508](https://github.com/Verified-zkEVM/ArkLib/pull/1508), [#1509](https://github.com/Verified-zkEVM/ArkLib/pull/1509)) |
| 7 | Lemma 3.11 | Rational Taylor coefficients `Nⱼ/S^(2j-1)` for `j ≥ 1`, numerator degree bounds, and polynomial-root reconstruction | — | coefficients and polynomial roots done ([#1508](https://github.com/Verified-zkEVM/ArkLib/pull/1508)); existence, uniqueness and the coefficient formula for power series formalized in [#1519](https://github.com/Verified-zkEVM/ArkLib/pull/1519) |
| 8 | Claims 4.8–4.9 and Lemma 4.7 | The nonpersistent count for one factor, through an incidence bound on a hypersurface in three chart coordinates. The hypersurface takes the place of the cover of dimension at most two. The proof of the incidence bound inducts on dimension over the agreement cuts, in place of the agreement-hyperplane induction. The sum over factors is part of the unit 9 count | 2, 6, 7 | done ([#1508](https://github.com/Verified-zkEVM/ArkLib/pull/1508), [#1509](https://github.com/Verified-zkEVM/ArkLib/pull/1509)) |
| 9 | Lemma 4.1 and Theorems 1.1, 4.10 | Parameter bounds and the final affine error bounds | 2, 5, 6, 8 | done ([#1508](https://github.com/Verified-zkEVM/ArkLib/pull/1508), [#1509](https://github.com/Verified-zkEVM/ArkLib/pull/1509)), including the floored Johnson factor of (4.13) |
| 10 | Theorem 5.2 | For `k = 2ʳ` rows, shared folding with degree `d + r`, threshold `A + r`, loss `r`, and error at most `rε`, where `ε` bounds every round. The proof packs rows into `F_{q^t}` with base-field challenges | 9 | formalized through the folding bound; the interleaved extension of the linear-claims bound remains open |
| 11 | Theorem 7.1 and Appendix A | Reed–Muller extension on subfield grids through the Pellikaan–Wu reduction | 9 | formalized through Theorem 7.1 in [#1547](https://github.com/Verified-zkEVM/ArkLib/pull/1547) |

In unit 3, `ℓ₀ = ⌊n(A - 1 - d)/((A - 1)² - nd)⌋` is the Johnson list bound from Theorem 5.1.
The quotient is real, and the floor rounds down.
Unit 10 applies the equal-degree guarantee in each folding round.

## Main ArkLib Touchpoints

- [`AffineCombiner/Basic.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Basic.lean)
  defines combined words, witnesses with agreement loss, exceptional candidates, and the error values.
- [`AffineCombiner/Separation.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Separation.lean)
  proves the two error lower bounds from Section 6.
- [`AffineCombiner/Probability.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Probability.lean)
  identifies the errors with native probabilities.
  Its zero-loss scalar equivalence and error equality use `CoreDefinitions.IsMCA` and
  `CoreDefinitions.mcaError` for the affine-line generator and `ReedSolomon.code domain (d + 1)`.
  `ReedSolomon.le_mcaError_affineLine_of_ceil_eq` gives a lower bound on this value.

- [`AffineCombiner/RationalPair.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/RationalPair.lean)
  bounds the exceptional challenges compatible with one rational pair.
- [`AffineCombiner/Persistent.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Persistent.lean)
  defines persistence and bounds persistent exceptional challenges using the Johnson bound
  `Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le`.
- [`AffineCombiner/LineEvaluation.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LineEvaluation.lean)
  defines the three variables, the weighted degrees, and evaluation along an affine challenge line.
- [`AffineCombiner/PersistenceDescent.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/PersistenceDescent.lean)
  descends cross-multiplied explanation identities and discards at most one denominator root.
- [`AffineCombiner/Interpolation.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Interpolation.lean)
  constructs the nonzero interpolant and its vanishing on agreeing candidates.
- [`AffineCombiner/InterpolationParams.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/InterpolationParams.lean)
  defines the interpolation parameters and proves the interpolation surplus.
- [`AffineCombiner/LineRoots.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/LineRoots.lean)
  counts vanishing lines and proves the discriminant and simple-root implications.
- [`AffineCombiner/FrobeniusFactor.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/FrobeniusFactor.lean)
  normalizes an irreducible factor, exports `R^(p^r) = Q(X^(p^r), Y^(p^r), Z)`,
  and transports roots along inverse-Frobenius challenges.
- [`AffineCombiner/TaylorChart.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/TaylorChart.lean)
  reconstructs regular roots in three chart coordinates and bounds the cleared cuts.

- [`AffineCombiner/ChartIncidence.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/ChartIncidence.lean)
  counts nonpersistent challenges through the three-coordinate incidence bound.
- [`AffineCombiner/ExceptionalCount.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/ExceptionalCount.lean)
  combines the content and irreducible-factor counts.
- [`AffineCombiner/Theorem.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Theorem.lean)
  proves the finite interpolation bound and the explicit bound of Theorem 1.1.
- [`AffineCombiner/EqualDegreeTheorem.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/EqualDegreeTheorem.lean)
  derives the one-row equal-degree reduction from the `t`-row one in `FoldingRound.lean` and
  proves the explicit equal-degree and linear-claim bounds of Theorem 5.1.

- [`AffineCombiner/EqualDegree.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/EqualDegree.lean)
  defines the equal-degree error and proves the one-row lemmas behind its reduction to the affine error with the rounded Johnson bound.

- [`AffineCombiner/EqualDegreeSampling.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/EqualDegreeSampling.lean)
  identifies this error with the supremum of native uniform probabilities over three challenges.

- [`AffineCombiner/Computable.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/Computable.lean)
  computes the affine, scalar, and equal-degree errors as exact nonnegative rationals.
  It proves that `ENNReal.ofReal` of the real cast of each value is the semantic error.

- [`AffineCombiner/SubspaceSeparation.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon/MutualCorrelatedAgreement/AffineCombiner/SubspaceSeparation.lean)
  proves the scalar lower bound with constant fractional agreement loss on additive domains.
  It uses the binary-group decomposition in `BinaryAddSubgroup.lean` and the degree bounds in
  `SubspacePolynomial.lean`.

The Taylor chart uses
[`RationalTaylorJointDegree.lean`](../../../ArkLib/Data/Polynomial/Differential/RationalTaylorJointDegree.lean)
and [`Differential/TaylorChart.lean`](../../../ArkLib/Data/Polynomial/Differential/TaylorChart.lean)
for the coefficient recurrence and polynomial-root reconstruction.
Its Frobenius specialization is in
[`FrobeniusTaylor.lean`](../../../ArkLib/ToMathlib/Polynomial/FrobeniusTaylor.lean).
The degree calculations use
[`CurriedDegree.lean`](../../../ArkLib/ToMathlib/MvPolynomial/CurriedDegree.lean) and
[`OptionWeightedDegree.lean`](../../../ArkLib/ToMathlib/MvPolynomial/OptionWeightedDegree.lean).
The count uses
[`AgreementIncidence.lean`](../../../ArkLib/ToMathlib/RingTheory/Nullstellensatz/AgreementIncidence.lean)
for incidence on the chart hypersurface.
These interfaces supply the algebraic inputs to the final bound.

## Representation Choices

The error values have type `ENNReal` and counting definitions without sampler assumptions.
`ReedSolomon.affineMcaError_eq_iSup_prob` and `ReedSolomon.scalarMcaError_eq_iSup_prob` identify
them with suprema of native uniform probabilities.
`ReedSolomon.scalarMcaError_zero_eq_mcaError` identifies the scalar error at loss zero with
`CoreDefinitions.mcaError` at the matching integer agreement threshold.

`ReedSolomon.affineMcaErrorRat`, `ReedSolomon.scalarMcaErrorRat`,
`ReedSolomon.equalDegreeMcaErrorRat`, and `ReedSolomon.linearClaimMcaErrorRat` compute the
corresponding worst-case errors exactly in `ℚ≥0`.
Each has an `ofReal_…` theorem equating the result with its semantic `ENNReal` error.
The evaluators reuse finite event counting and enumerate bounded CompPoly candidates.
The affine and scalar searches enumerate the second witness.
The equal-degree and linear-claim searches enumerate `W = F₀ + θ G₀`.
They recover the witnesses from `W` and the candidate.
They skip each `W` whose reconstructed second witness has degree at least `d`.
For each choice of words, weights, and claims, the linear-claim evaluator maximizes the number of
exceptional second-challenge pairs over replies separately at each first challenge.
It sums these maxima before taking the maximum over choices of words, weights, and claims.
`Probability.maxEventCount_eq_maxEventCountWithReply` identifies the maximum over message functions.
The module docstrings in `AffineCombiner/Computable.lean` and
`AffineCombiner/LinearClaimsExact.lean` give the costs of these exhaustive searches.

The output and first affine witness have degree at most `d`, which gives message length `d + 1`.
The second affine witness has degree below `d`, which gives message length `d`.
`ReedSolomon.evalOnPoints_mem_code_succ_of_degree_le` and
`ReedSolomon.evalOnPoints_mem_code_of_degree_lt` provide these code memberships.

Persistence uses `G = H/L`, with `deg H ≤ d`, a nonzero denominator of degree at most one,
and at least `B` candidate agreement points where `L` does not vanish and `H = Lg`.
The rational partner `F₀ = P - (α + βX)G` then agrees with `f` there too.
The persistence predicate does not bound the degree of `P`.
Exceptionality supplies that bound.
The paper fixes `B = ⌈(√ρ + η/2)n⌉ - 1`, while the interface allows any `B` satisfying the
counting theorem's hypotheses.
Each rational pair is assigned the persistence set of one chosen candidate.
These sets suffice for the Johnson bound because they are large and pairwise almost disjoint.

The Taylor chart accepts a finite family of multiplier polynomials. The Reed–Solomon
family is `(1, X)`. Its proof of Claims 4.8 and 4.9 uses three chart coordinates `(y₀, a, b)` over the algebraic
closure, rather than the paper's sets in `K^{d+3}` of dimension at most two.
The chart hypersurface is `R(c, a + cb, y₀) = 0`, of degree at most `h`.
Its agreement cuts have degree at most `2sdh`, where `s = p^r` is the Frobenius exponent.
`card_le_of_agreement_off_excluded_of_hypersurface` supplies the exponent two in the count.
Thus `h(2sdh · n/(A - B))² = 4d²s²h³(n/(A - B))²`, matching the paper's degree budget
`deg Vᵢ ≤ 4d²s²h³` times `v²`, with `v = n/(A - B)`.
The center `c` is an element of the algebraic closure chosen for each finite set of roots,
rather than the paper's transcendental `T₀`.

A positive-dimensional regular locus supplies a second chart point with a different challenge.
The linear descent lemma then supplies base-field identities `H(x) = L(x)g(x)`.
Discarding at most one zero of the nonzero linear denominator retains `B` regular agreements
from `B + 1` common cut points.
The paper instead chooses a second `F_q` triple in an affine space defined over `F_q`.
The generic count allows additional linear constraints on the reconstruction, as needed for
the trace image in Appendix A.
Both arguments are complete.

## Open Formalization Gaps

The interleaved extension of the linear-claims bound (5.5) has no Lean statement.

`ReedSolomon.affineMcaError_le_of_sum_lt` is Theorem 4.10 with the paper's hypotheses:
`M` from (4.1), `M ≥ 1`, (4.5), and `n (d + 1) < B²`, with the floored Johnson factor of (4.13).
The general statements, such as `ReedSolomon.affineMcaError_le_of_interpolation`, take `M` as a
free parameter and assume the full-constraint surplus.

The parameters take the multiplier degree `e`, with `e = 1` for Reed–Solomon. At `e = 0`,
the numerical hypothesis is automatic and `B + e < A` can fail.

The full-constraint surplus counts constraints for every order `s < m`, while (4.5) stops at
`min(m - 1, M)`.
`ReedSolomon.mul_card_constraintSupport_lt_card_monomialSupport_iff` proves the two equivalent
for `1 ≤ d ≤ n` and `M` from (4.1).
The constraint counts differ only when `M < min(m - 1, D)`.
In that case `mA - D - dj ≤ (m - 1 - j)d < n(m - j)` for every `j ≤ M`, so both conditions fail.

The paper reports a Lean formalization of Theorem 1.1.
It states that the equal-degree reductions in Section 5 and the Reed–Muller extension in
Section 7 and Appendix A are outside that formalization.
The paper does not cite a formalization artifact.

## Source Access

- Source metadata: [`../sources/CWYZ26/metadata.yml`](../sources/CWYZ26/metadata.yml)
- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)
