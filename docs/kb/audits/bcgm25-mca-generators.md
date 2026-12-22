# BCGM25 MCA generators: paper-to-Lean map

Maps Bordage–Chiesa–Guan–Manzur, *All Polynomial Generators Preserve Distance with Mutual
Correlated Agreement* (`BCGM25`, https://eprint.iacr.org/2025/2051) onto ArkLib's
`ArkLib/Data/CodingTheory/ProximityGenerator/` layer, and records where the formalization
departs from the paper as printed.

Declaration docstrings in those files state what each declaration says; the correspondence to
paper items, and the argument for the departures, live here.

Checked against the ePrint version of 2025 held at `~/abf26-refs/BCGM25.pdf`. Paper items are cited
by number, so re-check them against the version in hand before relying on a row.

## Definitions

| Paper | Lean | Notes |
|---|---|---|
| Def 3.2 (`F`-linear code, `Σ` an `F`-vector space) | `ModuleCode ι F A` | The paper's alphabet generality is why the layer takes a module alphabet `A`, not `F` |
| Def 3.3 (`k`-interleaving) | `Code.ModuleCode.moduleInterleavedCode` | Row-wise; `Code.projectedCodeSubmod_moduleInterleavedCode_iff` projects it; `Code.minRelHammingDistCode_moduleInterleavedCode` shows it preserves `δᵣ` |
| Def 3.7 (projected code) | `LinearCode.projectedCodeSubmod` | |
| Def 3.10 (generator) | `CoreDefinitions.Generator` | |
| Def 3.11 (zero-evading) | `CoreDefinitions.IsZeroEvadingGenerator` | |
| Def 3.12 (MDS generator) | `CoreDefinitions.IsMDSGenerator` | |
| Def 3.14 (MCA event and error) | `CoreDefinitions.IsMCA`, `CoreDefinitions.mcaError`, `CoreDefinitions.IsMCAGenerator` | Event and value are separate; the predicate is the value's bound |
| Def 3.19 (polynomial generator) | `CoreDefinitions.IsPolynomialGenerator`, `CoreDefinitions.IsPolynomialGeneratorOf`, `CoreDefinitions.IsPolynomialGeneratorOfFull` | The `Of` forms carry the polynomial family as data; `Full` fixes each seed set to `F` |
| Def 4.3 (tensor generator) | `CoreDefinitions.TensorGenerator`, `CoreDefinitions.TensorGenerator_Explicit` | Agree under `tensorProductPiFunEquiv`; the `s`-fold iteration is `PolynomialGenIsMCA.tensorGeneratorPi` |
| Def 6.3 (maximal agreement domain, maximal CA domain) | `LinearCode.IsMaxAgreementDomain`, `LinearCode.IsMaxCADomain` | Via Mathlib's order-theoretic `Maximal` on `Finset ι`; the CA membership is row-wise. Companions: extension to a maximal domain (`LinearCode.exists_subset_isMaxAgreementDomain`, `LinearCode.exists_subset_isMaxCADomain`) and the exact-agreement codeword of a maximal domain (`LinearCode.IsMaxAgreementDomain.exists_codeword`) |
| Error of Thm 6.1 | `mdsMCAError` | Reads the code only through `n` and `δᵣ` (`mdsMCAError_congr`). Its unique-decoding regime is `(⌊n·γ⌋ + 1)·(ℓ - 1) / \|S\|`, not the printed `max{n·γ, 1}·(ℓ - 1) / \|S\|`, which is false — see below |
| Def 8.1 (`ξ`, univariate-powers error) | `PolynomialGenIsMCA.powersMCAError` | `mdsMCAError` at output size `d + 1` (`mdsMCAError_eq_powersMCAError`, proved), so it carries the same unique-decoding correction |
| Def 9.1 (`ϵMCA,RS`, Reed–Solomon error) | `RSCode.reedSolomonMCAError` | Free `n` of the paper is `Fintype.card ι`; `[NeZero k]` excludes the `ρ = 0` degeneracy |

The paper types `ϵMCA : [0,1] → [0,1]`; ArkLib types the bound `I → ℝ≥0`. The codomain is widened
because `I` carries no `Add` and no ℕ-`SMul`, so the error arithmetic of Lemma 4.4 and Lemma 10.1
is unstatable in it. Bounds are therefore vacuous once they exceed `1`.

## Results

| Paper | Lean | Status |
|---|---|---|
| Lemma 3.6 (any `k` rows of an MDS generator matrix are independent), one direction | `isUnit_of_isMDSGenerator` | proved, for `k = ℓ` the full dimension of `C_G`: any `ℓ` distinct rows of `M_G` form an invertible matrix |
| Lemma 3.13 (an MDS generator is zero-evading with error `(ℓ - 1) / \|S\|`) | `card_filter_dotProduct_eq_zero_le_of_isMDSGenerator` (field alphabet), `card_filter_sum_smul_eq_le_of_isMDSGenerator` (module alphabet, two families) | proved as seed counts: at most `ℓ - 1` seeds, rather than as an `IsZeroEvadingGenerator` bound |
| Lemma 3.16 (monotone in the distance) | `CoreDefinitions.mcaError_mono` | proved |
| Lemma 4.1 (right multiplication by a matrix with a left pseudoinverse) | `LinearTransformations.mcaError_generatorByRightMul_le`, `LinearTransformations.pseudoinverseGen` | proved |
| Cor 4.2 (projection onto a subset of outputs) | `LinearTransformations.mcaError_projectedGenerator_le`, `LinearTransformations.generatorSubset` | proved |
| Lemma 4.4 (tensor generator), printed statement | `LinearTransformations.isMCAGenerator_tensorGenerator_tight` | proved, by an argument different from the paper's — see below |
| Lemma 4.4, other forms | `TensorMCA.isMCAGenerator_tensorGenerator_of_moduleInterleavedCode` (interleaved hypothesis, printed error), `TensorMCA.isMCAGenerator_tensorGenerator` (printed hypothesis, error scaled by `ℓ`) | proved |
| Lemma 4.4, `s`-fold iterations | `PolynomialGenIsMCA.isMCAGenerator_tensorGeneratorPi` (through the printed form), `PolynomialGenIsMCA.isMCAGenerator_tensorGeneratorPi_tight` (δᵣ-anchored factor hypothesis, routed through the interleaved form) | proved |
| Remark 3.20 (polynomial ⇒ zero-evading) | `PolynomialGenerator.poly_gen_is_zero_evading` | proved, total-degree variant |
| Lemma 3.22 (MCA implies CA) | — | not formalized; this is what licenses reading an `mcaError` bound as a correlated-agreement threshold statement |
| Lemma 7.1 (affine lines to affine spaces) | `AffineMCAMain.isMCAGenerator_affineSpaceGenerator_of_affineLineGenerator` | proved over module alphabets, at `ℓ ≥ 1` where the paper states `s ≥ 2`. At `ℓ = 1` the affine space generator *is* the affine line generator and the conclusion is immediate, since the scaled error `(1 - 1/\|F\|)⁻¹ · ϵMCA` only exceeds `ϵMCA`; the proof covers that case uniformly |
| Thm 6.1 (MCA for **MDS** generators) | `isMCAGenerator_of_isMDSGenerator` | proved in both regimes; the proof splits on the three branches of `mdsMCAError`, closing the unique-decoding one by Lemma 6.2 below (at the corrected error) and the list-decoding one by the seed count `card_filter_isMCA_le_of_isMDSGenerator_of_le_one_sub` (Claims 6.7–6.9). The list-decoding branch forces `ρ_C + η < 1` (`one_sub_add_lt_one_of_le_one_sub_rpow`), so the degenerate case where the margin `β - α` vanishes cannot occur there. Stated over module codes, matching the paper's `Σ`-generality; the error depends on the code only through `n` and `δᵣ`, which is what lets it discharge the interleaved hypotheses of the tight tensor induction. The restricted-seed univariate instance is `PolynomialGenIsMCA.isMCAGenerator_univariatePowersGeneratorOn` |
| Lemma 3.23 (Corrádi) | `Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le` | already in ArkLib, division-free: `\|T\|·(A² - nD) ≤ n·(A - D)`, which at `A = αn`, `D = ρn` is the paper's `m ≤ (α - ρ)/(α² - ρ)` |
| Lemma 5.2 (codeword span) | `exists_codewordSpan_of_isMDSGenerator` | proved; the hypothesis `\|A₁ ∩ ⋯ ∩ A_{ℓ+1}\| > n - Δ_C` is stated as `\|(A₀ ∩ T')ᶜ\| < d_C`, with `A₀` any set inside the first `ℓ` agreement sets. Used by Lemma 6.2 and Lemma 6.4 |
| Lemma 5.3 (close generated words force close families) | `hammingDist_lt_of_isMDSGenerator` | proved for MDS generators, with the seed count `ε·\|S\| = ℓ - 1` of Lemma 3.13 in place of a zero-evading error; `Δ_{Σ^ℓ}` is `hammingDist` of the transposed families, and `\|A\| > (e/t)·ε·\|S\|` is stated as `e·(ℓ - 1) < t·\|A\|`. Used by Lemma 6.2 at `t = 1` |
| Lemma 6.2 (Thm 6.1, unique-decoding regime) | `mcaError_le_mdsMCAError_of_lt`, seed count `card_filter_isMCA_le_of_isMDSGenerator` | proved, at error `(⌊n·γ⌋ + 1)·(ℓ - 1) / \|S\|`, stated pointwise at every radius below `δ_C / (ℓ + 1)` as the paper does. The printed error `max{n·γ, 1}·(ℓ - 1) / \|S\|` is false and the paper's own argument gives the corrected one — see below |
| Lemma 6.4 (intersecting maximal agreement domains give a maximal CA domain) | `isMaxCADomain_inf_of_isMDSGenerator` | proved; the missing-position hypothesis is stated as `\|(⋂ Aⱼ)ᶜ\| < d_C`, the form the distance argument consumes. Its maximality half is `subset_isMaxAgreementDomain_of_isMDSGenerator`, which also states the "from the proof of Lemma 6.4" step of the list-decoding count of Thm 6.1 (`A₀ ⊆ T_x` when `\|A₀ ∩ T_x\| > n - Δ_C`, at `B := A₀`) |
| Lemma 6.5 (any `ℓ` domains over a maximal CA domain intersect exactly in it) | `inf_isMaxAgreementDomain_eq_of_isMDSGenerator` | proved |
| Lemma 6.6 (seed count for strictly larger maximal agreement domains) | `card_le_pred_mul_card_compl_of_isMDSGenerator` | proved, with `n - \|A\|` as `\|Aᶜ\|`; no `ℓ ≥ 2` hypothesis, the degenerate `ℓ ≤ 1` cases hold by the same argument. Derived from `sum_card_sdiff_le_pred_mul_card_compl_of_isMDSGenerator`, the proof's inequality `∑ᵢ \|Bᵢ \ A\| ≤ (ℓ - 1)·\|⋃ᵢ Bᵢ \ A\|` with non-strict `A ⊆ Bᵢ`; the "modifying the proof of Lemma 6.6" step of the list-decoding count of Thm 6.1 is the same inequality with `\|Bᵢ \ A\| ≥ m` |
| Claim 6.7 (few large maximal CA domains) | `card_filter_isMaxCADomain_mul_le_one`, with `IsMaxCADomain.eq_of_card_compl_inter_lt_minDist` | proved, as `m · η ≤ 1` rather than `m ≤ 1/η`. The pairwise-intersection fact (distinct maximal CA domains meet in at most `n - d_C` positions) is generator-free and lives beside the definition in `LinearCode.lean`. The Corrádi bound is applied at `a = ⌈n · α⌉`; the conversion uses only `n · α ≤ a ≤ n`, so the rounding is lossless |
| Claim 6.8 (few seeds strictly extend a large maximal CA domain) | `card_le_of_ssubset_isMaxAgreementDomain_of_isMDSGenerator` | proved; the paper's "without loss of generality `T` is a maximal agreement domain" is a hypothesis, discharged at the call site by `exists_subset_isMaxAgreementDomain` |
| Claim 6.9 (few seeds avoid every large maximal CA domain) | `card_mul_le_of_forall_not_subset_of_isMDSGenerator` | proved, stated division-free as the disjunction of the two cleared bounds of the paper's `max`. The probabilistic step is the generic `Finset.exists_injective_two_mul_card_filter_lt_card_inf_inter` (`ArkLib/Data/Finset/TupleIntersection.lean`): an incidence identity, Jensen, and a birthday bound, with no probability monad. The paper's birthday hypothesis `\|B²\| > ℓ(ℓ+1)/η` is stronger than the `ℓ(ℓ-1)/η` the proof needs |
| Thm 6.1, list-decoding seed count (body of the paper's proof) | `card_filter_isMCA_le_of_isMDSGenerator_of_le_one_sub` | proved, at abstract thresholds `α`, `β`; the `B⁽¹⁾`/`B⁽²⁾` partition with Claims 6.7–6.9 |
| Thm 8.2 (polynomial generators, arbitrary linear codes) | `PolynomialGenIsMCA.isMCAGenerator_of_isPolynomialGeneratorOf` | proved, now unconditionally since Thm 6.1 is proved: the tensor stage is `isMCAGenerator_tensorGeneratorPi_tight`. Strengthenings over the paper: no `ℓ ≥ 2` hypothesis, and the `d = 0` factor case (skipped by the paper's proof) is proved via the vacuous-event argument |
| Lemma 9.3 (`G_d` for Reed–Solomon) | `RSCode.isMCAGenerator_univariatePowersGenerator` | proved from exact Johnson power agreement and the finite explicit-multiplicity comparison; one exceptional set works for every candidate and every MCA witness subset |
| Thm 9.2 (polynomial generators, Reed–Solomon up to Johnson) | `RSCode.isMCAGenerator_of_isPolynomialGeneratorOfFull` | proved from Lemma 9.3 and the tight tensor theorem; the printed proof has a separate gap, see below |
| Lemma 10.1 (`ϵMCA(C^k) ≤ k · ϵMCA(C)`) | — | not formalized |

## Lemma 6.2: the printed unique-decoding error is off by one

Lemma 6.2 (and so the first regime of Thm 6.1) prints the error `max{n·γ, 1}·(ℓ - 1) / |S|` for
`γ < δ_C / (ℓ + 1)`. Write `e := ⌊n·γ⌋`. The bound holds for `e = 0`, where it is the
zero-evading error `(ℓ - 1) / |S|` of Lemma 3.13, and fails for every `e ≥ 1`:

Take the affine line generator `G(x) = (1, x)` over `F` (so `ℓ = 2`, `S = F`, `C_G = RS[F, F, 2]`
is MDS of dimension `2`), any linear code `C` with `(ℓ + 1)·e < d_C`, a set `E` of `e + 1`
positions, and words `u₁ := η₁`, `u₂ := η₂` supported on `E` with pairwise distinct ratios
`η₁[i] / η₂[i]`, `i ∈ E`. For `x_i := -η₁[i] / η₂[i]` the combination `u₁ + x_i·u₂` vanishes at
`i` and is supported on `E \ {i}`, so it agrees with the codeword `0` on `T := [n] \ (E \ {i})`,
`|T| = n - e ≥ n·(1 - γ)`. But `u₁|_T ∉ C|_T`: a codeword agreeing with `u₁` on `T` would be a
nonzero codeword supported on `E`, of weight `e + 1 < d_C`. So all `e + 1` seeds `x_i` witness
the MCA event, whereas the printed bound allows `n·γ·(ℓ - 1) = e` of them when `n·γ` is an
integer. Concretely, `F = 𝔽₇`, `C = RS[𝔽₇, 𝔽₇, 2]` (`n = 7`, `d_C = 6`), `γ = 1/7`: two bad
seeds against a printed bound of one. A brute-force check of this family at `p ∈ {7, 11}`,
`e ∈ {1, 2}` finds exactly `e + 1` bad seeds each time.

The slip is in the sentence "By Lemma 5.3 and its proof, this implies that the correlated
agreement set `T̃` has size `|T̃| > n·(1 - γ)`". The double counting behind Lemma 5.3 gives
`(n - |T̃|)·(|B| - (ℓ - 1)) ≤ |B|·e`, which under the standing assumption `|B| > (e + 1)(ℓ - 1)`
yields only `n - |T̃| ≤ e`, not `n - |T̃| < n·γ`. Feeding that into the final count
`|B| ≤ (n - |T̃|)·(ℓ - 1)` gives `|B| ≤ e·(ℓ - 1)`, contradicting `|B| > (e + 1)(ℓ - 1)`; so the
argument proves `|B| ≤ (e + 1)·(ℓ - 1)` and no more. The example above attains it, so
`(⌊n·γ⌋ + 1)·(ℓ - 1) / |S|` is the tight unique-decoding error of this argument, and it is what
`mdsMCAError` and (through `mdsMCAError_eq_powersMCAError`) `powersMCAError` carry. Below `1/n` it coincides with the printed value. The formal proof in
`ArkLib/Data/CodingTheory/ProximityGenerator/MDSGenerator.lean` follows the paper's argument
with this correction: it is the seed count `card_filter_isMCA_le_of_isMDSGenerator`, converted to
an `mcaError` bound by `CoreDefinitions.mcaError_le_of_exists_exceptional_set`.

## Lemma 4.4: the printed statement

Lemma 4.4 assumes both generators have MCA for `C` and concludes error `ϵMCA + ϵ′MCA`. Its proof
splits the tensor event by the law of total probability and bounds Equation (5), whose clauses are

- `∀ i ∈ [ℓ]`, `(Σ_j G′(x′)_j u_{(i,j)})|_T ∈ C|_T`, and
- `∃ k ∈ [ℓ] × [ℓ′]`, `u_k|_T ∉ C|_T`,

by "ϵ′MCA(γ), the MCA error of G′". A single application of `G′`'s MCA at a fixed family does not
give this. The bad index `k = (i₀, j₀)` is determined by the event and so depends on the outer seed
`x′`, which means the family fed to `G′` is not fixed. Two repairs keep the paper's split:

1. Apply `G′`'s MCA to the `ℓ`-fold interleaving `C^ℓ ⊆ (Σ^ℓ)ⁿ` with the family
   `w_j := (u_{(1,j)}, …, u_{(ℓ,j)})`. The `∀ i` clause is exactly membership in the interleaved
   projected code, `w` does not depend on `x′`, and the printed error is reached.
   → `TensorMCA.isMCAGenerator_tensorGenerator_of_moduleInterleavedCode`, hypothesis at the interleaving.
2. Union-bound over the `ℓ` rows, paying a factor `ℓ`.
   → `TensorMCA.isMCAGenerator_tensorGenerator`, hypothesis as printed, error
   `ϵMCA + ℓ · ϵ′MCA`.

`TensorMCA.isMCAGenerator_of_moduleInterleavedCode` shows form 1's hypothesis is a strengthening of
form 2's.

The printed statement holds as stated, by a different split
(`LinearTransformations.isMCAGenerator_tensorGenerator_tight`). Write `W_{x′,i} := Σ_j G′(x′)_j u_{(i,j)}`
and `V_{x,j} := Σ_i G(x)_i u_{(i,j)}`; the tensor combination is `Σ_i G(x)_i W_{x′,i}` and also
`Σ_j G′(x′)_j V_{x,j}`. Choose a family `Z_{x′}` for `G` that depends on `x′` only:

- if some `T` of the required size has every `W_{x′,i}|_T ∈ C|_T` but some `u_{(i₀,j₀)}|_T ∉ C|_T`,
  take the column `Z_{x′} := (u_{(i,j₀)})_i`. At a bad `(x, x′)`, either `G′` is bad for the family
  `V_x` at `x′`, or every `V_{x,j}|_T ∈ C|_T`, in particular `Σ_i G(x)_i u_{(i,j₀)}`, so `G` is bad
  for `Z_{x′}` at `x` on `T`;
- otherwise take `Z_{x′} := (W_{x′,i})_i`. At a bad `(x, x′)` some `W_{x′,i}` fails on the tensor
  witness set, so `G` is bad for `Z_{x′}` at `x`.

The bad event lies in `{G bad for Z_{x′} at x} ∪ {G′ bad for V_x at x′}`. The first family is
fixed once `x′` is, and the second once `x` is, so each marginal MCA bound applies for every value
of the other seed, and the union bound gives `ϵMCA + ϵ′MCA` with no interleaved hypothesis and no
seed-size condition.

### Where the two headline theorems stand

BCGM25 invokes Lemma 4.4 twice.

- **Thm 8.2** (polynomial generators). The base MCA comes from Thm 6.1, whose error reads the code
  only through `n` and `δᵣ` (`mdsMCAError_congr`), both preserved by interleaving
  (`Code.minRelHammingDistCode_moduleInterleavedCode`). The δᵣ-anchored induction
  `isMCAGenerator_tensorGeneratorPi_tight` discharges every interleaved hypothesis through form 1,
  and `isMCAGenerator_of_isPolynomialGeneratorOf` reaches the paper's exact error.
- **Thm 9.2** (Reed–Solomon, list-decoding regime). The base MCA comes from Lemma 9.3, which is
  Reed–Solomon-specific, and the interleaving `RS^ℓ ⊆ (F^ℓ)ⁿ` is not a Reed–Solomon code, so form 1
  is not available. `isMCAGenerator_of_isPolynomialGeneratorOfFull` uses the printed form through
  `isMCAGenerator_tensorGeneratorPiUnivariate`, applying the proved Lemma 9.3 at
  `RS[F, D, k]` itself. Both the base and tensor steps are kernel checked.

## Lemma 9.3: the exact-agreement route

`ReedSolomon.exists_johnson_curve_exactPowerAgreement` constructs one exceptional set before
choosing a seed or an agreeing polynomial. Its size is at most the curve degree times the finite
Johnson line count at height `h + 1` (`johnsonSuccExceptionCount`), which is at most twice the
line count at height `h`. A primitive symbolic certificate at height `ℓ·(h + 1) − 1` feeds the
ordinary power-equation theorem, so the result has no characteristic restriction.

`ProximityGap.mcaError_powers_le_of_exactPowerAgreement` converts that conclusion to MCA:
exact equality of the full agreement set lets the coefficient codewords restrict to every
large witness subset. There is no union bound over subsets. The arithmetic theorem
`two_mul_johnsonExceptionCount_le_explicit_budget` fits the count inside Definition 9.1's
seventh-power budget, without changing `reedSolomonMCAError`.

The wrapper also covers the boundary cases: dimension-one codes use
`uniformExactPowerAgreement_constantCode`, full codes (including an empty evaluation domain)
have zero MCA error, and the degree-zero powers generator returns its only input word.
The error definition's other branch uses the probability bound one. The powers theorem,
`isMCAGenerator_tensorGeneratorPiUnivariate`, and the full-field polynomial theorem each depend
only on `propext`, `Classical.choice`, and `Quot.sound`.

## Curve and weighted compatibility interfaces

The exact-set bridge also proves the legacy curve and weighted statements. The general curve
wrapper and all four weighted wrappers require `0 < deg`; the former zero-dimension statements
were false. The unprimed weighted curve theorem now samples a uniform field parameter, rather
than sampling distinct image points uniformly. Polynomial maps can have unequal fibers, so these
are different distributions. Affine sampling still uses uniform points in the affine space,
justified by the equal-fiber coefficient map even for dependent generators.

`exists_exactPowerAgreement_unique` upgrades the sharp common decoder to exact power agreement
with at most `ℓ·n` exceptional seeds: uniqueness identifies every close candidate, and a union
of coordinate polynomial root sets excludes accidental agreement. The generic weighted bridge
then retains the chosen decoder's entire agreement set. Coordinate weights are normalized by the
code length, not by their sum, and are distinct from Johnson interpolation weights.

`Combine.combine_theorem` additionally requires `0 < dstar`; its old degree-zero case was false.
The folding theorem discharges its positive degree automatically. Cardinality-only wrappers drop
unused sampling instances, and the weighted wrappers drop unused `k`/`δ` parameters.

## A separate gap in the source

The proof of Thm 9.2 writes "By Lemma 9.3, `G_d` has mutual correlated agreement for any linear
code `C` with error `ϵMCA,RS,d`", but Lemma 9.3 is stated only for `RS[F, D, k]`. The parallel
sentence in the proof of Thm 8.2 ("for any `F`-linear code `C`") *is* justified, by Thm 6.1; the
Thm 9.2 one is not justified by the lemma it cites. The formalized proof does not use that
sentence: with the printed Lemma 4.4 proved, it needs Lemma 9.3 only at `RS[F, D, k]`.
