/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Instances.BinaryAffine.Protocol
public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.RoundCheck
public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.FreeThreshold
public import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.InterleavedJohnson

/-!
# Binary-field affine WHIR: knowledge soundness

This module proves the knowledge soundness of binary-field affine WHIR
(`Whir.binaryAffineWhir`), a generic binary-affine instance that models no deployed system (see
`ArkLib.ProofSystem.Whir.Instances.BinaryAffine` for its scope), from numerical certificates. It
instantiates the bounds and the hypotheses of the generic theorems
(`Whir.whir_rbrKnowledgeSoundness` and its corollaries) with the binary-field components:

* Each fold uses the free-threshold count of [CWYZ26] (`ReedSolomon.freeAffineCount`)
  with the persistence threshold, multiplicity and degree budgets of `Whir.RoundCert`.
  The equal-degree round also includes a Johnson term.
* The Johnson bound for interleaved Reed–Solomon codes bounds the candidate list sizes
  (`ReedSolomon.card_interleavedAgreementList_code_le_johnson`).
* The out-of-domain sample of each level has the collision bound of its kind
  (`Whir.OodSampleKind.sample_collisionBound`). For messages of `2 ^ c` coefficients over a field
  of `q` elements, the univariate novel-basis sample costs `(2 ^ c - 1) / q` per sample and pair
  of candidates, and the multilinear sample `OutOfDomainSample.eq` costs `c q ^ (c - 1) / q ^ c`,
  that is `c / q` (`Whir.binaryAffineOodErr`).
* The miss probability satisfies the density bound of `PositionSampler.iid` and
  `PositionSampler.dedup`.
* The power schedule is zero evading (`BatchSchedule.power_isZeroEvading`).

The sum `Whir.binaryAffineErrorSum` gives an upper bound on the protocol error. It adds the
estimates above over the levels and the closing stage.

## Main definitions

* `Whir.RoundCert`, `Whir.BinaryAffineLevelCert`, `Whir.BinaryAffineCloseCert`,
  `Whir.BinaryAffineCerts`: the numerical certificates.
* `Whir.AffineMode.foldErr`: the error of a fold round from the free-threshold count.
* `Whir.JohnsonListBound`: the Johnson condition on a list size.
* `Whir.BinaryAffineSecure`: the numerical hypotheses of knowledge soundness.
* `Whir.binaryAffineBounds` gives the computable parameters for extraction.
* `Whir.binaryAffineErrors` gives the fractional estimates for each stage.
* `Whir.binaryAffineErrorSum` gives the closed-form upper bound on the protocol error.
* `Whir.binaryAffineExtract`, `Whir.binaryAffineKnowledgeStateFunction`: the extractor and the
  state function.
* `Whir.RoundCert.check`: a Boolean certificate check, sound for `FreeThresholdParams`.

## Main statements

* `Whir.binaryAffineSecure_whirSecurity`: the numerical hypotheses give `WhirSecurity`.
* `Whir.binaryAffineWhirErrorSum_eq`, `Whir.binaryAffineWhirErrorSum_le`: the generic error sum
  equals `binaryAffineErrorSum`.
* `Whir.binaryAffine_rbrKnowledgeSoundness`: round-by-round knowledge soundness.
* `Whir.binaryAffine_nonAdaptiveKnowledgeSoundnessWithResources`: knowledge soundness with the
  measured straight-line extractor and the error `binaryAffineErrorSum`.
* `Whir.binaryAffine_srKnowledgeSoundnessWithResources` and
  `Whir.binaryAffine_fiatShamir_knowledgeSoundnessWithResources` bound the error and cost of
  extraction for state restoration and Fiat–Shamir.
* `Whir.binaryAffine_fiatShamir_knowledgeSoundness` gives the existential Fiat–Shamir result.
* `Whir.binaryAffineKnowledgeStateFunction_extractAlong`: the extractor of the state function is
  `binaryAffineExtract`.

## Implementation notes

* **Grinding.** The theorems here have no proof-of-work rounds. As D22 decision 8 asks, grinding
  belongs to the Fiat–Shamir compiler: a caller that grinds wraps the verifier with
  `withGrinding` and uses the transfers of `ArkLib.Interactive.FiatShamir.Grind`.
* **The equal-degree round.** The joint error ε bounds the exceptional fraction of pairs
  of challenges. At cutoff δ = max(1/q, √ε), the pre-challenge costs ε/δ and the main
  challenge costs δ plus the claim error. The round therefore costs at least 2√ε, half the
  security bits of ε (see the implementation notes of `ArkLib.ProofSystem.Whir.Protocol.FoldJoint`).
  Ordinary affine rounds have a trivial pre-challenge.
* **Decoding.** Both affine modes lose at most one agreement per fold. The free-threshold
  inequality gives at least `2 ^ c + 1` agreeing positions for rows of width `2 ^ c`.
  The extractor takes the first such positions in domain order and tries omitting each in turn.
* **Computability.** `binaryAffineBounds` contains the encodings, thresholds and list sizes
  for extraction. Only the security proofs use the fractional estimates in `binaryAffineErrors`.
* **Zero out-of-domain samples.** The certificate then requires a list size at most one.
  For a threshold at most the domain size, the Johnson estimate here gives a list bound
  of at least two. Indeed, writing `x = √(d/n)`, we have `2ηx ≤ 2(1 - x)x ≤ 1/2`.
  A higher threshold makes the next stage's miss bound at least one. Use a positive sample
  count for a nontrivial total bound with these certificates.
* **Certificates.** A round certificate fixes the persistence threshold `B`, the multiplicity `m`
  and the degree budgets `D` and `M` of the interpolation of [CWYZ26]. `RoundCert.check` tests a
  certificate in closed form with `ReedSolomon.checkIntegerAffineParams`, so a concrete
  certificate is checked by `decide`. `RoundCert.freeThresholdParams_of_checkAffineFoldRound`
  turns the per-round check `ReedSolomon.checkAffineFoldRound` into free-threshold parameters at
  the degree bound `2 ^ κ - 1 + k`, which the rows of the deployed table (the `DeployedTable`
  test of `AffineCombiner`) use. The certificates of this instance use the degree bound
  `2 ^ (k' + c') - 1` of the committed code instead. For `0 < k < 2 ^ κ` the two bounds never
  agree. The rows of the deployed table therefore do not discharge the certificates of this
  instance.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Lin, S.-J., Chung, W.-H., and Han, Y. S., *Novel polynomial basis and its application to
    Reed–Solomon erasure codes*][LCH14]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo Interaction OracleComp PFunctor ReedSolomon
open scoped ENNReal

/-! ## Certificates

The protocol executes the folds in decreasing order `j = k - 1, ..., 0`. Both `rounds` and
`foldList` use the fold index `j`, so their first entries describe the **last** fold.
Starting from agreement threshold `Ain`, fold `j` takes input at threshold `Ain + (k - j - 1)`
and produces output at threshold `Ain + (k - j)`.
-/

/-- **The certificate of one fold round**: the persistence threshold `B`, the multiplicity `m`,
the `(Y, Z)`-degree budget `D` and the `Z`-degree budget `M` of the free-threshold count
(`ReedSolomon.FreeThresholdParams`). -/
structure RoundCert : Type where
  /-- The persistence threshold. -/
  B : ℕ
  /-- The multiplicity. -/
  m : ℕ
  /-- The `(Y, Z)`-degree budget. -/
  D : ℕ
  /-- The `Z`-degree budget. -/
  M : ℕ
  deriving DecidableEq, Repr

/-- The certificate of a round that no certificate list covers. -/
instance : Inhabited RoundCert := ⟨⟨0, 0, 0, 0⟩⟩

/-- **The certificate of a level**: the threshold of the new word, the certificates of the fold
rounds, the list sizes of the inputs of the fold rounds, and the list size of the new word. -/
structure BinaryAffineLevelCert : Type where
  /-- The threshold of the new word. -/
  Aout : ℕ
  /-- Fold certificates indexed by `j`. Index zero certifies the last fold at output
  threshold `Ain + k`. -/
  rounds : List RoundCert
  /-- Input list bounds indexed by `j`. Index zero bounds the last fold's input at
  threshold `Ain + k - 1`. -/
  foldList : List ℕ
  /-- The list size of the new word. -/
  listSize : ℕ
  deriving DecidableEq, Repr

/-- The certificate of fold round `j` of a level. -/
def BinaryAffineLevelCert.round (cert : BinaryAffineLevelCert) (j : ℕ) : RoundCert :=
  cert.rounds.getD j default

/-- The list size of the input of fold round `j` of a level. -/
def BinaryAffineLevelCert.foldListAt (cert : BinaryAffineLevelCert) (j : ℕ) : ℕ :=
  cert.foldList.getD j 0

/-- **The certificate of the closing stage**: the certificates of the fold rounds and the list
sizes of their inputs. -/
structure BinaryAffineCloseCert : Type where
  /-- Fold certificates indexed by `j`. Index zero certifies the last fold at output
  threshold `A + k`. -/
  rounds : List RoundCert
  /-- Input list bounds indexed by `j`. Index zero bounds the last fold's input at
  threshold `A + k - 1`. -/
  foldList : List ℕ
  deriving DecidableEq, Repr

/-- The certificate of fold round `j` of the closing stage. -/
def BinaryAffineCloseCert.round (cert : BinaryAffineCloseCert) (j : ℕ) : RoundCert :=
  cert.rounds.getD j default

/-- The list size of the input of fold round `j` of the closing stage. -/
def BinaryAffineCloseCert.foldListAt (cert : BinaryAffineCloseCert) (j : ℕ) : ℕ :=
  cert.foldList.getD j 0

/-! ## Decidable certificate checks -/

/-- **The check of a round certificate** at the domain size `n`, degree `d` and threshold `A`:
the closed-form test `ReedSolomon.checkIntegerAffineParams`, and the `Z`-degree budget is
`ReedSolomon.integerRootBudget`. -/
def RoundCert.check (n d A : ℕ) (r : RoundCert) : Bool :=
  checkIntegerAffineParams n d A r.m r.D r.B && r.M == integerRootBudget d A r.m r.D

/-- **Soundness of the round check.** A passing certificate gives free-threshold parameters. -/
theorem RoundCert.freeThresholdParams_of_check {n d A : ℕ} {r : RoundCert}
    (h : r.check n d A = true) : FreeThresholdParams n d A r.B r.m r.D r.M := by
  simp only [RoundCert.check, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.2]
  exact (integerAffineParams_of_check h.1).toFreeThresholdParams

/-- **A passing check of a fold round** (`ReedSolomon.checkAffineFoldRound`) gives
free-threshold parameters on the block length `2 ^ (κ + R)`, the degree bound `2 ^ κ - 1 + k`
and the threshold `Aend - (k - j)` of the round, at the `Z`-degree budget
`ReedSolomon.integerRootBudget`. -/
theorem RoundCert.freeThresholdParams_of_checkAffineFoldRound {q κ R k Aend j m D B budget : ℕ}
    (hq : 0 < q) (h : checkAffineFoldRound q κ R k Aend j m D B budget = true) :
    FreeThresholdParams (roundBlockLength κ R) (roundDegreeBound κ k)
      (roundAgreementThreshold k Aend j) B m D
      (integerRootBudget (roundDegreeBound κ k) (roundAgreementThreshold k Aend j) m D) :=
  (checkAffineFoldRound_sound hq h).1.toFreeThresholdParams

/-- **The check of the fold rounds of a level** of `k` rounds from the threshold `Ain`, on a
domain of `n` points and the degree bound `d`: every round certificate passes `RoundCert.check`
at output threshold `foldThr Ain k 1 j`. The check starts with the last fold (`j = 0`). -/
def BinaryAffineLevelCert.checkRounds (n d Ain k : ℕ) (cert : BinaryAffineLevelCert) : Bool :=
  (List.range k).all fun j => (cert.round j).check n d (foldThr Ain k 1 j)

/-- A passing level check gives free-threshold parameters at every round. -/
theorem BinaryAffineLevelCert.freeThresholdParams_of_checkRounds {n d Ain k : ℕ}
    {cert : BinaryAffineLevelCert} (h : cert.checkRounds n d Ain k = true) (j : ℕ) (hj : j < k) :
    FreeThresholdParams n d (foldThr Ain k 1 j) (cert.round j).B (cert.round j).m
      (cert.round j).D (cert.round j).M :=
  RoundCert.freeThresholdParams_of_check
    (List.all_eq_true.mp h j (List.mem_range.mpr hj))

/-- **The check of the fold rounds of the closing stage** of `k` rounds from the threshold `A`,
on a domain of `n` points and the degree bound `d`. The check starts with the last fold
(`j = 0`) and tests index `j` at output threshold `foldThr A k 1 j`. -/
def BinaryAffineCloseCert.checkRounds (n d A k : ℕ) (cert : BinaryAffineCloseCert) : Bool :=
  (List.range k).all fun j => (cert.round j).check n d (foldThr A k 1 j)

/-- A passing check of the closing stage gives free-threshold parameters at every round. -/
theorem BinaryAffineCloseCert.freeThresholdParams_of_checkRounds {n d A k : ℕ}
    {cert : BinaryAffineCloseCert} (h : cert.checkRounds n d A k = true) (j : ℕ) (hj : j < k) :
    FreeThresholdParams n d (foldThr A k 1 j) (cert.round j).B (cert.round j).m
      (cert.round j).D (cert.round j).M :=
  RoundCert.freeThresholdParams_of_check
    (List.all_eq_true.mp h j (List.mem_range.mpr hj))

/-! ## Errors -/

/-- **The free-threshold error of the affine round** over a field of `q` elements, on a
domain of `n` points, at the degree bound `d` and the threshold `A`: the count
`freeAffineCount q n d A D M B / q ^ 2` of the certificate `r`. -/
noncomputable def affineCountError (q n d A : ℕ) (r : RoundCert) : ℝ≥0∞ :=
  ENNReal.ofReal ((freeAffineCount q n d A r.D r.M r.B : ℝ) / (q : ℝ) ^ 2)

/-- **The rounded-down Johnson list size** `⌊n (A - 1 - d) / ((A - 1) ^ 2 - n d)⌋` of the
equal-degree error. -/
noncomputable def johnsonFloor (n d A : ℕ) : ℕ :=
  ⌊(n : ℝ) * ((A : ℝ) - 1 - d) / (((A : ℝ) - 1) ^ 2 - n * d)⌋₊

/-- An upper bound on the joint exceptional fraction for a certified round.
The equal-degree combiner adds the rounded Johnson list size divided by the field
size to the affine count bound. -/
noncomputable def AffineMode.foldErr (mode : AffineMode) (q n d A : ℕ) (r : RoundCert) :
    ℝ≥0∞ :=
  match mode with
  | .affine => affineCountError q n d A r
  | .equalDegree => ENNReal.ofReal ((freeAffineCount q n d A r.D r.M r.B : ℝ) / (q : ℝ) ^ 2 +
      (johnsonFloor n d A : ℝ) / q)

/-- **The miss error of the positions**: `s` positions on a domain of `n` points all fall in a set
of at most `g` points with probability at most `(g / n) ^ s`. -/
noncomputable def binaryAffineMissErr (n s g : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((g : ℝ) / n) ^ s)

/-- **The out-of-domain error** of the sample of `kind` on messages of `2 ^ c` coefficients over a
field of `q` elements, for a list of `L` candidates. Write `M` for the collision count
`kind.maxCollisions q c` and `Q` for the challenge count `kind.chalCount q c`. There is no error
with no sample. A block of `s` samples has the collision bound `choose L 2 * M ^ s / Q ^ s`, and a
sequence of `s` samples has `s` times the bound `choose L 2 * M / Q` of one sample. One univariate
sample gives `M / Q = (2 ^ c - 1) / q`, and one multilinear sample gives
`M / Q = c q ^ (c - 1) / q ^ c = c / q`. -/
noncomputable def binaryAffineOodErr (kind : OodSampleKind) (q c L : ℕ) : OodMode → ℝ≥0∞
  | .none => 0
  | .block s => ENNReal.ofReal
      (((L.choose 2 * kind.maxCollisions q c ^ s : ℕ) : ℝ) / (kind.chalCount q c : ℝ) ^ s)
  | .seq s => s * ENNReal.ofReal
      (((L.choose 2 * kind.maxCollisions q c : ℕ) : ℝ) / kind.chalCount q c)

/-- **The error of the power schedule** of arity `t` over a field of `q` elements, for a list of
`L` candidates: `L (t - 1) / q`. -/
noncomputable def binaryAffineBatchErr (q t L : ℕ) : ℝ≥0∞ :=
  L * ENNReal.ofReal (((t - 1 : ℕ) : ℝ) / q)

/-! ## Numerical hypotheses -/

/-- **The Johnson condition on a list size.** On a domain of `n > 0` points with the degree bound
`d > 0`, some `η > 0` puts the threshold `A` at least `(√(d / n) + η) n` and the list size `L` at
least `1 / (2 η √(d / n))`. Then every word has at most `L` codewords of the Reed–Solomon code of
degree at most `d` that agree with it on `A` positions
(`ReedSolomon.card_interleavedAgreementList_code_le_johnson`). -/
def JohnsonListBound (n d A L : ℕ) : Prop :=
  0 < d ∧ 0 < n ∧ ∃ η : ℝ, 0 < η ∧ (√((d : ℝ) / n) + η) * n ≤ A ∧
    1 / (2 * η * √((d : ℝ) / n)) ≤ L

/-- **The numerical hypotheses of a level** of `k` rounds from the threshold `Ain`, on the old
domain `N₀` and the new domain `N₁`. Both domains have room for their messages. Every fold round
has free-threshold parameters at its threshold. The lists of the fold rounds and of the new word
satisfy the Johnson condition. With no out-of-domain sample, the new word has at most one
candidate. -/
structure BinaryAffineLevelCert.Secure {F : Type} [Field F] (k : ℕ) {k' c' : ℕ}
    (N₀ : NovelDomain F (k' + c')) (N₁ : NovelDomain F c') (cfg : BinaryAffineLevelConfig)
    (Ain : ℕ) (cert : BinaryAffineLevelCert) : Prop where
  /-- The old domain has room for the folded message. -/
  card : 2 ^ (k' + c') ≤ Fintype.card N₀.D.carrier
  /-- The new domain has room for the new message. -/
  newCard : 2 ^ c' ≤ Fintype.card N₁.D.carrier
  /-- The certificate at index `j` applies at the output threshold of fold `j`,
  which is `Ain + k` for the last fold (`j = 0`). -/
  rounds : ∀ j < k, FreeThresholdParams (Fintype.card N₀.D.carrier) (2 ^ (k' + c') - 1)
    (foldThr Ain k 1 j) (cert.round j).B (cert.round j).m (cert.round j).D (cert.round j).M
  /-- The list bound at index `j` satisfies the Johnson condition at the input threshold
  of fold `j`, which is `Ain + k - 1` for the last fold. -/
  foldList : ∀ j < k, JohnsonListBound (Fintype.card N₀.D.carrier) (2 ^ (k' + c') - 1)
    (foldThr Ain k 1 (j + 1)) (cert.foldListAt j)
  /-- The list of the new word satisfies the Johnson condition. -/
  newList : JohnsonListBound (Fintype.card N₁.D.carrier) (2 ^ c' - 1) cert.Aout cert.listSize
  /-- With no out-of-domain sample, the new word has at most one candidate. -/
  unique : cfg.oodMode.samples = 0 → cert.listSize ≤ 1

/-- **The numerical hypotheses of the closing stage** of `k` rounds from the threshold `A` on
the domain `N`. The domain has room for the folded message, every fold round has free-threshold
parameters, and the lists of the fold rounds satisfy the Johnson condition. -/
structure BinaryAffineCloseCert.Secure {F : Type} [Field F] (k : ℕ) {n : ℕ}
    (N : NovelDomain F n) (A : ℕ) (cert : BinaryAffineCloseCert) : Prop where
  /-- The domain has room for the folded message. -/
  card : 2 ^ n ≤ Fintype.card N.D.carrier
  /-- The certificate at index `j` applies at the output threshold of fold `j`,
  which is `A + k` for the last fold (`j = 0`). -/
  rounds : ∀ j < k, FreeThresholdParams (Fintype.card N.D.carrier) (2 ^ n - 1)
    (foldThr A k 1 j) (cert.round j).B (cert.round j).m (cert.round j).D (cert.round j).M
  /-- The list bound at index `j` satisfies the Johnson condition at the input threshold
  of fold `j`, which is `A + k - 1` for the last fold. -/
  foldList : ∀ j < k, JohnsonListBound (Fintype.card N.D.carrier) (2 ^ n - 1)
    (foldThr A k 1 (j + 1)) (cert.foldListAt j)

section Telescope

variable {F : Type} [Field F]

/-- **The certificates of a telescope**: one level certificate per level. -/
def BinaryAffineLevels.Certs {k kf n nf : ℕ} {N : NovelDomain F n} {Nf : NovelDomain F nf} :
    BinaryAffineLevels F k N kf Nf → Type
  | .nil _ => Unit
  | @BinaryAffineLevels.cons _ _ _ k' c' _ _ _ _ _ _ _ rest => BinaryAffineLevelCert × rest.Certs

/-- **The threshold of the last word** of a telescope with the certificates `cs`: the first
threshold with no level, and the threshold of the new word of the last level otherwise. -/
def BinaryAffineLevels.outThr {k kf n nf : ℕ} {N : NovelDomain F n} {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → ℕ → Ls.Certs → ℕ
  | .nil _, Ain, _ => Ain
  | @BinaryAffineLevels.cons _ _ _ k' c' _ _ _ _ _ _ _ rest, _, cs => rest.outThr cs.1.Aout cs.2

/-- **The numerical hypotheses of a telescope**: every level satisfies
`BinaryAffineLevelCert.Secure` at its input threshold. -/
def BinaryAffineLevels.Secure {k kf n nf : ℕ} {N : NovelDomain F n} {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → ℕ → Ls.Certs → Prop
  | .nil _, _, _ => True
  | @BinaryAffineLevels.cons _ _ k _ _ _ _ N₀ N₁ _ _ cfg rest, Ain, cs =>
    cs.1.Secure k N₀ N₁ cfg Ain ∧ rest.Secure cs.1.Aout cs.2

variable {k n : ℕ} {N : NovelDomain F n}

/-- **The certificates of binary-field affine WHIR**: the certificates of the levels and of the
closing stage. -/
structure BinaryAffineCerts (P : BinaryAffineParams F k N) : Type where
  /-- The certificates of the levels. -/
  levels : P.levels.Certs
  /-- The certificate of the closing stage. -/
  close : BinaryAffineCloseCert

/-- **The numerical hypotheses of knowledge soundness of binary-field affine WHIR** from the
threshold `Ain` of the first word: the levels are secure, and the closing stage is secure at the
threshold of the last word. -/
structure BinaryAffineSecure (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) : Prop where
  /-- The levels are secure. -/
  levels : P.levels.Secure Ain cs.levels
  /-- The closing stage is secure. -/
  close : cs.close.Secure P.kf P.Nf (P.levels.outThr Ain cs.levels)

end Telescope

/-! ## Bounds -/

section Bounds

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The old encoding, degree and list sizes used by the level extractor. -/
def binaryAffineLevelBounds (mode : AffineMode) (k : ℕ) {k' c' : ℕ}
    (N₀ : NovelDomain F (k' + c')) (N₁ : NovelDomain F c') (cfg : BinaryAffineLevelConfig)
    (Ain : ℕ) (cert : BinaryAffineLevelCert) :
    LevelBounds (binaryAffineLevelSpec mode k N₀ N₁ cfg) Ain cert.Aout where
  E := N₀.encoding
  d := 2 ^ (k' + c') - 1
  foldList := cert.foldListAt
  listSize := cert.listSize

/-- The working encoding, degree and list sizes used by the closing extractor. -/
def binaryAffineCloseBounds (mode : AffineMode) (k : ℕ) {n : ℕ}
    (N : NovelDomain F n) (cfg : BinaryAffineCloseConfig) (A : ℕ) (cert : BinaryAffineCloseCert) :
    CloseBounds (binaryAffineCloseSpec mode k N cfg) A where
  E := N.encoding
  d := 2 ^ n - 1
  foldList := cert.foldListAt

/-- **The bounds of a telescope** from the threshold `Ain`: `binaryAffineLevelBounds` at every
level. -/
def BinaryAffineLevels.toBounds {k kf n nf : ℕ} {N : NovelDomain F n}
    {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → (Ain : ℕ) → Ls.Certs → Ls.toLevels.Bounds Ain
  | .nil _, _, _ => ()
  | @BinaryAffineLevels.cons _ _ k _ _ _ _ N₀ N₁ _ mode cfg rest, Ain, cs =>
    ⟨cs.1.Aout, binaryAffineLevelBounds mode k N₀ N₁ cfg Ain cs.1,
      rest.toBounds cs.1.Aout cs.2⟩

/-- The bounds of a telescope end at the threshold `BinaryAffineLevels.outThr`. -/
theorem BinaryAffineLevels.outThr_toBounds {k kf n nf : ℕ} {N : NovelDomain F n}
    {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → (Ain : ℕ) → (cs : Ls.Certs) →
      Ls.toLevels.outThr Ain (Ls.toBounds Ain cs) = Ls.outThr Ain cs
  | .nil _, _, _ => rfl
  | @BinaryAffineLevels.cons _ _ _ k' c' _ _ _ _ _ _ _ rest, _, cs => rest.outThr_toBounds _ cs.2

variable {k n : ℕ} {N : NovelDomain F n}

/-- **The bounds of binary-field affine WHIR** from the threshold `Ain` of the first word: the
bounds of the levels and of the closing stage. -/
def binaryAffineBounds (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) : WhirBounds (binaryAffineWhirSpec P) Ain where
  levels := P.levels.toBounds Ain cs.levels
  close := binaryAffineCloseBounds P.closeMode P.kf P.Nf P.close _ cs.close

/-- The fold and miss errors for one stage. Equal-degree rounds use a positive cutoff
to split the joint estimate between the pre-challenge and the main challenge. -/
noncomputable def AffineMode.stageErrors (mode : AffineMode) (q n d A k queries : ℕ)
    (round : ℕ → RoundCert) : StageErrors :=
  let ε := fun j => mode.foldErr q n d (foldThr A k 1 j) (round j)
  { foldErr := ε
    missErr := binaryAffineMissErr n queries (A + k - 1)
    cutoff := fun j => match mode with
      | .affine => none
      | .equalDegree => some (max (1 / q) (ε j ^ (1 / 2 : ℝ))) }

/-- Level errors in execution order. Entries beyond the last level are unused. -/
noncomputable def BinaryAffineLevels.errors {k kf n nf : ℕ} {N : NovelDomain F n}
    {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → ℕ → Ls.Certs → WhirErrors
  | .nil _, _, _ => fun _ => { foldErr := fun _ => 0, missErr := 0 }
  | @BinaryAffineLevels.cons _ _ k k' c' _ _ N₀ _ _ mode cfg rest, Ain, cs =>
    fun
    | 0 => mode.stageErrors (Fintype.card F) (Fintype.card N₀.D.carrier)
        (2 ^ (k' + c') - 1) Ain k cfg.queries cs.1.round
    | i + 1 => rest.errors cs.1.Aout cs.2 i

/-- The closing estimates occupy index zero. Index `i + 1` gives the estimates of level `i`. -/
noncomputable def binaryAffineErrors (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) : WhirErrors
  | 0 => P.closeMode.stageErrors (Fintype.card F) (Fintype.card P.Nf.D.carrier)
      (2 ^ P.nf - 1) (P.levels.toLevels.outThr Ain (P.levels.toBounds Ain cs.levels))
      P.kf P.close.queries cs.close.round
  | i + 1 => P.levels.errors Ain cs.levels i

end Bounds

/-! ## The closed-form error -/

section ErrorSum

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The closed-form error of a level** of `k` rounds from the threshold `Ain`: the two challenge
charges per fold, the claim errors `2 L / q` of the fold lists, the out-of-domain error,
the miss error and the batching error, where `q = |F|`. -/
noncomputable def binaryAffineLevelErrorSum (mode : AffineMode) (k : ℕ) {k' c' : ℕ}
    (N₀ : NovelDomain F (k' + c')) (cfg : BinaryAffineLevelConfig) (Ain : ℕ)
    (cert : BinaryAffineLevelCert) : ℝ≥0∞ :=
  let e := mode.stageErrors (Fintype.card F) (Fintype.card N₀.D.carrier) (2 ^ (k' + c') - 1)
    Ain k cfg.queries cert.round
  ∑ j : Fin k, (e.pre j + (e.main j + (cert.foldListAt j : ℝ≥0∞) * 2 / Fintype.card F)) +
    binaryAffineOodErr cfg.oodKind (Fintype.card F) (k' + c') cert.listSize cfg.oodMode +
    binaryAffineMissErr (Fintype.card N₀.D.carrier) cfg.queries (Ain + k - 1) +
    binaryAffineBatchErr (Fintype.card F) cfg.arity cert.listSize

/-- **The closed-form error of the closing stage** of `k` rounds from the threshold `A`: the fold
errors with the claim errors of the fold lists, the miss error, and in the batched mode the
error `(t - 1) / q` of the power schedule of arity `t`. -/
noncomputable def binaryAffineCloseErrorSum (mode : AffineMode) (k : ℕ) {n : ℕ}
    (N : NovelDomain F n) (cfg : BinaryAffineCloseConfig) (A : ℕ)
    (cert : BinaryAffineCloseCert) : ℝ≥0∞ :=
  let e := mode.stageErrors (Fintype.card F) (Fintype.card N.D.carrier) (2 ^ n - 1)
    A k cfg.queries cert.round
  ∑ j : Fin k, (e.pre j + (e.main j + (cert.foldListAt j : ℝ≥0∞) * 2 / Fintype.card F)) +
    binaryAffineMissErr (Fintype.card N.D.carrier) cfg.queries (A + k - 1) +
    match cfg.checkMode with
    | .direct => 0
    | .batched => binaryAffineBatchErr (Fintype.card F) cfg.checkArity 1

/-- **The closed-form error of a telescope**: the sum of `binaryAffineLevelErrorSum` over its
levels. -/
noncomputable def BinaryAffineLevels.errorSum {k kf n nf : ℕ} {N : NovelDomain F n}
    {Nf : NovelDomain F nf} : (Ls : BinaryAffineLevels F k N kf Nf) → ℕ → Ls.Certs → ℝ≥0∞
  | .nil _, _, _ => 0
  | @BinaryAffineLevels.cons _ _ k _ _ _ _ N₀ _ _ mode cfg rest, Ain, cs =>
    binaryAffineLevelErrorSum mode k N₀ cfg Ain cs.1 + rest.errorSum cs.1.Aout cs.2

variable {k n : ℕ} {N : NovelDomain F n}

/-- **The closed-form error bound for binary-field affine WHIR** from the threshold `Ain`.
The sum includes the level bounds and the closing bound at the last threshold. Every term is
explicit: the free-threshold counts `freeAffineCount` of the fold rounds, the claim errors of the
fold lists, the out-of-domain collision errors, the density miss errors and the power-schedule
errors. -/
noncomputable def binaryAffineErrorSum (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) : ℝ≥0∞ :=
  P.levels.errorSum Ain cs.levels +
    binaryAffineCloseErrorSum P.closeMode P.kf P.Nf P.close (P.levels.outThr Ain cs.levels)
      cs.close

omit [DecidableEq F] in
/-- The collision count of each sample kind gives the stated error in each sampling mode. -/
private theorem OodSampleKind.ood_error (kind : OodSampleKind) {c : ℕ} (N : NovelDomain F c)
    (L : ℕ) (mode : OodMode) :
    oodStageErrorSum (kind.sample N) L mode =
      binaryAffineOodErr kind (Fintype.card F) c L mode := by
  cases mode <;>
    simp [oodStageErrorSum, binaryAffineOodErr, OutOfDomainSample.collisionProbBound,
      OutOfDomainSample.block]

/-- The generic level error counts the same folds, samples and batch as the explicit sum. -/
private theorem level_error_eq (mode : AffineMode) (k : ℕ) {k' c' : ℕ}
    (N₀ : NovelDomain F (k' + c')) (N₁ : NovelDomain F c') (cfg : BinaryAffineLevelConfig)
    (Ain : ℕ) (cert : BinaryAffineLevelCert) :
    levelErrorSum _ (binaryAffineLevelBounds mode k N₀ N₁ cfg Ain cert)
        (mode.stageErrors (Fintype.card F) (Fintype.card N₀.D.carrier) (2 ^ (k' + c') - 1)
          Ain k cfg.queries cert.round) =
      binaryAffineLevelErrorSum mode k N₀ cfg Ain cert := by
  cases hb : cfg.batchMode <;>
    simp [levelErrorSum, binaryAffineLevelErrorSum, binaryAffineLevelBounds, splitRoundSum,
      levelBatchError, hb, BinaryAffineBatchMode.toBatchMode, binaryAffineLevelSpec,
      foldChalError, ← OodSampleKind.ood_error cfg.oodKind N₀, batchError, evasionError,
      BatchSchedule.evasionProbBound, BatchSchedule.power, binaryAffineBatchErr] <;> rfl

/-- The generic and explicit error sums agree along the telescope. -/
private theorem BinaryAffineLevels.error_eq {k kf n nf : ℕ} {N : NovelDomain F n}
    {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → (Ain : ℕ) → (cs : Ls.Certs) →
      whirLevelsErrorSum Ls.toLevels Ain (Ls.toBounds Ain cs) (Ls.errors Ain cs) =
        Ls.errorSum Ain cs
  | .nil _, _, _ => rfl
  | @BinaryAffineLevels.cons _ _ k _ _ _ _ N₀ N₁ _ mode cfg rest, Ain, cs =>
    congrArg₂ (· + ·) (level_error_eq mode k N₀ N₁ cfg Ain cs.1) (rest.error_eq _ cs.2)

/-- The closing stage adds a power-schedule error only for a batched check. -/
private theorem close_error_eq (mode : AffineMode) (k : ℕ) {n : ℕ}
    (N : NovelDomain F n) (cfg : BinaryAffineCloseConfig) (A : ℕ) (cert : BinaryAffineCloseCert) :
    closeErrorSum _ (binaryAffineCloseBounds mode k N cfg A cert)
        (mode.stageErrors (Fintype.card F) (Fintype.card N.D.carrier) (2 ^ n - 1)
          A k cfg.queries cert.round) =
      binaryAffineCloseErrorSum mode k N cfg A cert := by
  cases h : cfg.checkMode <;>
    simp [closeErrorSum, binaryAffineCloseErrorSum, binaryAffineCloseBounds,
      splitRoundSum, binaryAffineCloseSpec, foldChalError, h, closeCheckErrorSum,
      tailErrorSum, AffineMode.stageErrors,
      evasionError, BatchSchedule.evasionProbBound, BatchSchedule.power, binaryAffineBatchErr]

/-- The generic error sum `whirErrorSum` for `binaryAffineErrors` equals the closed-form sum
`binaryAffineErrorSum`. -/
theorem binaryAffineWhirErrorSum_eq (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) :
    whirErrorSum (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
        (binaryAffineErrors P Ain cs) =
      binaryAffineErrorSum P Ain cs := by
  unfold whirErrorSum binaryAffineErrorSum
  refine congrArg₂ (· + ·) (P.levels.error_eq Ain cs.levels) ?_
  exact (close_error_eq P.closeMode P.kf P.Nf P.close _ cs.close).trans
    (congrArg (fun A => binaryAffineCloseErrorSum P.closeMode P.kf P.Nf P.close A cs.close)
      (P.levels.outThr_toBounds Ain cs.levels))

/-- The generic error sum is at most `binaryAffineErrorSum` (`binaryAffineWhirErrorSum_eq`). -/
theorem binaryAffineWhirErrorSum_le (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) :
    whirErrorSum (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
        (binaryAffineErrors P Ain cs) ≤
      binaryAffineErrorSum P Ain cs :=
  (binaryAffineWhirErrorSum_eq P Ain cs).le

end ErrorSum

/-! ## The components of the security hypotheses -/

section Components

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A free-threshold certificate bounds the exceptional pairs at round `j`.
The affine pre-challenge is trivial. The equal-degree round uses the joint estimate. -/
theorem AffineMode.round_mcaEstimate [CharP F 2] (mode : AffineMode) {c : ℕ}
    (N : NovelDomain F c) (j d A k queries : ℕ) (round : ℕ → RoundCert)
    (h : FreeThresholdParams (Fintype.card N.D.carrier) d (foldThr A k 1 j)
      (round j).B (round j).m (round j).D (round j).M) :
    (mode.round F N.D.carrier c N.mulX).McaEstimate N.dom j d (foldThr A k 1 j)
      (mode.stageErrors (Fintype.card F) (Fintype.card N.D.carrier) d A k queries round) := by
  have hm := (mode.round_securityProperties N).mca j d (foldThr A k 1 j)
  cases mode
  · have : Subsingleton (FoldingRound.affine F N.D.carrier c N.mulX).PreChal :=
      inferInstanceAs (Subsingleton PUnit)
    exact FoldingRound.McaBoundAt.of_subsingleton
      (R := FoldingRound.affine F N.D.carrier c N.mulX)
      fun f => (hm f).trans (interleavedAffineMcaError_le_freeAffineCount N.dom (2 ^ j) h)
  · refine ⟨lt_of_lt_of_le ?_ (le_max_left _ _), fun f => (hm f).trans ?_⟩
    · exact ENNReal.div_pos_iff.mpr ⟨one_ne_zero, ENNReal.natCast_ne_top _⟩
    · exact interleavedEqualDegreeMcaError_le_of_freeThresholdParams N.dom (2 ^ j) h

open Polynomial

omit [Fintype F] [DecidableEq F] in
/-- A message supported at index zero encodes a constant on the whole domain. -/
private theorem NovelDomain.enc_constant {c : ℕ} (N : NovelDomain F c) (a : F)
    (x : N.D.carrier) : N.code.enc (Pi.single 0 a) x = a := by
  rw [ProductEncoding.novelBasis_enc_apply, AdditiveNTT.Coset.novelEval,
    ← Fin.sum_univ_eq_sum_range]
  simp [Pi.single_apply, AdditiveNTT.Coset.novel]

omit [Fintype F] [DecidableEq F] in
/-- A polynomial of degree below `D` has a novel-basis representation supported below `D`. -/
private theorem NovelDomain.exists_supported [CharP F 2] {c : ℕ} (N : NovelDomain F c)
    (D : ℕ) (hD : D ≤ 2 ^ c) (q : F[X]) (hq : q.degree < D) :
    ∃ m : Fin (2 ^ c) → F, (∀ w : Fin (2 ^ c), D ≤ w.val → m w = 0) ∧
      ∀ x, N.code.enc m x = q.eval (N.dom x) := by
  induction D generalizing q with
  | zero =>
    have : q = 0 := by
      ext i
      exact ((degree_lt_iff_coeff_zero q 0).mp hq i (Nat.zero_le i)).trans (coeff_zero i).symm
    subst q
    exact ⟨0, fun _ _ => rfl, fun x => by rw [map_zero, eval_zero]; rfl⟩
  | succ D ih =>
    have hdiv : q.divX.degree < D := by
      rw [degree_lt_iff_coeff_zero]
      intro i hi
      rw [coeff_divX]
      exact (degree_lt_iff_coeff_zero q _).mp hq _ (Nat.succ_le_succ hi)
    obtain ⟨m, hm, he⟩ := ih (Nat.le_of_succ_le hD) q.divX hdiv
    obtain ⟨hs, hx⟩ := MulX.novelBasis_spec N.dom c N.β N.hβ D m hD hm
    refine ⟨N.mulX.mulX m + Pi.single 0 (q.coeff 0), ?_, ?_⟩
    · intro w hw
      have hne : w ≠ 0 := by intro e; subst w; simp at hw
      rw [Pi.add_apply, hs w hw, Pi.single_eq_of_ne hne, add_zero]
    · intro x
      rw [map_add, Pi.add_apply, N.enc_constant, ← hx, he]
      have h := congrArg (eval (N.dom x)) (X_mul_divX_add q)
      rw [eval_add, eval_mul, eval_X, eval_C] at h
      exact h

omit [Fintype F] [DecidableEq F] in
/-- Injectivity forces a recovered row of strict degree to have zero top coefficient. -/
private theorem NovelDomain.support_of_degree [CharP F 2] {c : ℕ} (N : NovelDomain F c)
    (hcard : 2 ^ c ≤ Fintype.card N.D.carrier) (m : Fin (2 ^ c) → F)
    (q : F[X]) (hq : q.degree < ↑(2 ^ c - 1 : ℕ))
    (he : ∀ x, N.code.enc m x = q.eval (N.dom x)) :
    ∀ w : Fin (2 ^ c), 2 ^ c - 1 ≤ w.val → m w = 0 := by
  obtain ⟨m', hm', he'⟩ := N.exists_supported _ (Nat.sub_le _ _) q hq
  have h : m = m' :=
    N.encoding.enc_injective hcard (funext fun x => (he x).trans (he' x).symm)
  exact h.symm ▸ hm'

omit [Fintype F] [DecidableEq F] in
/-- The affine column identity needs headroom only in the even rows multiplied by `X`. -/
private theorem NovelDomain.affine_column [CharP F 2] {c j : ℕ} (N : NovelDomain F c)
    (α β : F) (m : Fin (2 ^ (j + c + 1)) → F)
    (hs : ∀ (u : Fin (2 ^ j)) (w : Fin (2 ^ c)), 2 ^ c - 1 ≤ w.val →
      Fin.evens (rows (j + 1) (castMessageBits j m)) u w = 0) (x : N.D.carrier) :
    affineFoldColumn 0 α β (N.dom x)
        (N.code.interleavedWord (j + 1) (castMessageBits j m) x) =
      N.code.interleavedWord j (affineFoldMessage N.mulX 0 α β m) x := by
  funext u
  have he : rows j (mixedEven 0 m) u = Fin.evens (rows (j + 1) (castMessageBits j m)) u := by
    simp [mixedEven, rows_partialEvalLow]
  have hx := (MulX.novelBasis_spec N.dom c N.β N.hβ (2 ^ c - 1) (rows j (mixedEven 0 m) u)
    (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (he.symm ▸ hs u)).2 x
  have hl : rows j (affineFoldMessage N.mulX 0 α β m) u =
      rows j (partialEvalLow 1 m) u + α • rows j (mixedEven 0 m) u +
        β • N.mulX.mulX (rows j (mixedEven 0 m) u) := by
    change _ + β • rows j (N.mulX.mapRows j (mixedEven 0 m)) u = _
    rw [MulX.mapRows, rows_ofRows]
    rfl
  unfold EvaluableCode.interleavedWord
  rw [hl, map_add, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, ← hx, he,
    rows_partialEvalLow]
  simp only [affineFoldColumn, Fin.odds, Fin.evens, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sub_self, zero_smul, one_smul, zero_add, zero_mul, add_zero]
  rw [add_mul, ← add_assoc, mul_assoc]
  rfl

/-- **The row lift of the rounds over the novel basis.** In characteristic two, if the domain has
room for the message, every mode satisfies `RowLiftCompat` for the novel-basis encoding at the
degree bound `2 ^ c - 1`. -/
theorem AffineMode.round_rowLiftCompat [CharP F 2] (mode : AffineMode) {c : ℕ}
    (N : NovelDomain F c) (hcard : 2 ^ c ≤ Fintype.card N.D.carrier) (j : ℕ) :
    (mode.round F N.D.carrier c N.mulX).RowLiftCompat N.encoding j (2 ^ c - 1) := by
  cases mode with
  | affine =>
    intro pre ch Q m hd he
    refine N.affine_column ch.1 ch.2 m fun u => ?_
    apply N.support_of_degree hcard _ _ _ (he ⟨2 * u.val, by rw [pow_succ]; omega⟩)
    simpa [FoldingRound.RowDegreeBound, AffineMode.round, FoldingRound.affine] using
      hd ⟨2 * u.val, by rw [pow_succ]; omega⟩
  | equalDegree =>
    intro pre ch Q m hd he
    refine (AffineMode.equalDegree.round_complete N j).column pre ch m (2 ^ c - 1)
      (Nat.sub_add_cancel Nat.one_le_two_pow).le fun v => ?_
    exact N.support_of_degree hcard _ _ (hd v) (he v)

/-- **The Johnson bound on the candidates of a novel-basis code.** If the domain has room for the
message and the Johnson condition holds at the threshold `A` and the list size `L`, then every
word has at most `L` candidates. The candidates are interleaved codewords of the Reed–Solomon code
of degree at most `2 ^ c - 1`, so this is
`ReedSolomon.card_interleavedAgreementList_code_le_johnson`. -/
theorem NovelDomain.card_candidates_le_of_johnson {c : ℕ} (N : NovelDomain F c)
    (hcard : 2 ^ c ≤ Fintype.card N.D.carrier) {k A L : ℕ}
    (h : JohnsonListBound (Fintype.card N.D.carrier) (2 ^ c - 1) A L)
    (f : N.D.carrier → Fin (2 ^ k) → F) : (candidates N.code k A f).card ≤ L := by
  obtain ⟨hd, hn, η, hη, hA, hL⟩ := h
  rw [card_candidates_eq _ (N.encoding.enc_injective hcard)]
  have he : Set.range N.code.enc =
      (ReedSolomon.code N.dom (2 ^ c) : Set (N.D.carrier → F)) :=
    congrArg SetLike.coe N.encoding.range_enc
  have hj := card_interleavedAgreementList_code_le_johnson N.dom hd hn hη hA (Matrix.of f)
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at hj
  rw [he]
  exact_mod_cast hj.trans hL

/-- The position sampler of every mode has the miss bound `densityPow`. -/
theorem SamplerMode.missBound (mode : SamplerMode) (ι : Type) [Fintype ι] [DecidableEq ι]
    (s : ℕ) : (mode.sampler ι s).MissBound := by
  cases mode
  · exact PositionSampler.iid_missBound s
  · exact PositionSampler.dedup_missBound s

/-- **The miss error of the positions.** For every mode, the positions all fall in a set of
fewer than `g + 1` positions with probability at most `binaryAffineMissErr`. -/
theorem SamplerMode.missCount_le (mode : SamplerMode) (ι : Type) [Fintype ι] [DecidableEq ι]
    (s g : ℕ) (good : Finset ι) (hg : good.card < g + 1) :
    ((mode.sampler ι s).missCount good : ℝ≥0∞) / Fintype.card (Fin s → ι) ≤
      binaryAffineMissErr (Fintype.card ι) s g := by
  have h : ∀ a, a < g + 1 →
      (mode.sampler ι s).miss a ≤ PositionSampler.densityPow ι s g := by
    intro a ha
    have hle : PositionSampler.densityPow ι s a ≤ PositionSampler.densityPow ι s g :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ ha) (by positivity)) s
    cases mode <;> exact hle
  have hm := (mode.missBound ι s).miss_div_le_ofReal _ _ h good hg
  simpa [PositionSampler.densityPow, binaryAffineMissErr] using hm

end Components

/-! ## The security hypotheses -/

section Security

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The threshold of fold round `j` of the bounds of a level is `foldThr Ain k 1 j`. -/
@[simp]
theorem binaryAffineLevelBounds_thr (mode : AffineMode) (k : ℕ) {k' c' : ℕ}
    (N₀ : NovelDomain F (k' + c')) (N₁ : NovelDomain F c') (cfg : BinaryAffineLevelConfig)
    (Ain : ℕ) (cert : BinaryAffineLevelCert) (j : ℕ) :
    (binaryAffineLevelBounds mode k N₀ N₁ cfg Ain cert).thr j = foldThr Ain k 1 j := by
  simp [LevelBounds.thr, binaryAffineLevelSpec]

/-- The fold threshold leaves room to discard one position before decoding a row. -/
private theorem affine_decode_threshold {n c A B m D M : ℕ}
    (h : FreeThresholdParams n (2 ^ c - 1) A B m D M) : 2 ^ c + 1 ≤ A := by
  have hBn := h.persistenceThreshold_lt.le.trans h.threshold_le
  have hwidth : 2 ^ c < B := by
    by_contra! hB
    apply h.mul_lt_persistenceThreshold_sq.not_ge
    rw [Nat.sub_add_cancel Nat.one_le_two_pow]
    exact Nat.mul_le_mul hBn hB
  exact Nat.succ_le_of_lt (hwidth.trans h.persistenceThreshold_lt)

/-- **The numerical hypotheses of a level give `LevelSecurity`.** In characteristic two, a level
certificate that satisfies `BinaryAffineLevelCert.Secure` gives the hypotheses of the generic
theorem for the bounds `binaryAffineLevelBounds`. -/
theorem binaryAffineLevelSecurity [CharP F 2] (mode : AffineMode) (k : ℕ) {k' c' : ℕ}
    (N₀ : NovelDomain F (k' + c')) (N₁ : NovelDomain F c') (cfg : BinaryAffineLevelConfig)
    (Ain : ℕ) (cert : BinaryAffineLevelCert) (h : cert.Secure k N₀ N₁ cfg Ain) :
    LevelSecurity (binaryAffineLevelSpec mode k N₀ N₁ cfg)
      (binaryAffineLevelBounds mode k N₀ N₁ cfg Ain cert)
      (mode.stageErrors (Fintype.card F) (Fintype.card N₀.D.carrier) (2 ^ (k' + c') - 1)
        Ain k cfg.queries cert.round) where
  threshold j hj := by
    rw [binaryAffineLevelBounds_thr]
    simpa only [binaryAffineLevelSpec, AffineMode.round_loss] using
      affine_decode_threshold (h.rounds j hj)
  encoding := rfl
  dom := rfl
  degree := Nat.sub_add_cancel Nat.one_le_two_pow
  card := h.card
  claimSoundness j _ := (mode.round_securityProperties N₀).claimSoundness j
  mca j hj := by
    rw [binaryAffineLevelBounds_thr]
    exact mode.round_mcaEstimate N₀ j _ Ain k cfg.queries cert.round (h.rounds j hj)
  witnessLift j _ := by
    rw [binaryAffineLevelBounds_thr]
    exact (mode.round_securityProperties N₀).nonExceptionalWitnessLift j (2 ^ (k' + c') - 1)
      (foldThr Ain k 1 j)
  rowLift j _ := mode.round_rowLiftCompat N₀ h.card j
  foldList j hj y := by
    rw [binaryAffineLevelBounds_thr]
    exact N₀.card_candidates_le_of_johnson h.card (h.foldList j hj) _
  newList g := N₁.card_candidates_le_of_johnson h.newCard h.newList g
  unique := h.unique
  coversIdx := fun _ _ => List.mem_singleton_self _
  collision := fun _ => cfg.oodKind.sample_collisionBound N₀
  miss good hg := by
    rw [binaryAffineLevelBounds_thr, foldThr] at hg
    exact cfg.sampler.missCount_le N₀.D.carrier cfg.queries (Ain + k - 1) good (by omega)
  zeroEvading := by
    cases hb : cfg.batchMode <;>
      simp only [binaryAffineLevelSpec, hb, BinaryAffineBatchMode.toBatchMode] <;>
      exact BatchSchedule.power_isZeroEvading _
  reachable _ _ _ := by
    cases hb : cfg.batchMode <;>
      simp only [binaryAffineLevelSpec, hb, BinaryAffineBatchMode.toBatchMode] <;>
      trivial

/-- **The numerical hypotheses of the closing stage give `CloseSecurity`.** In characteristic
two, a certificate that satisfies `BinaryAffineCloseCert.Secure` gives the hypotheses of the
generic theorem for the bounds `binaryAffineCloseBounds`. -/
theorem binaryAffineCloseSecurity [CharP F 2] (mode : AffineMode) (k : ℕ) {n : ℕ}
    (N : NovelDomain F n) (cfg : BinaryAffineCloseConfig) (A : ℕ)
    (cert : BinaryAffineCloseCert) (h : cert.Secure k N A) :
    CloseSecurity (binaryAffineCloseSpec mode k N cfg)
      (binaryAffineCloseBounds mode k N cfg A cert)
      (mode.stageErrors (Fintype.card F) (Fintype.card N.D.carrier) (2 ^ n - 1)
        A k cfg.queries cert.round) := by
  have hthr (j : ℕ) : (binaryAffineCloseBounds mode k N cfg A cert).thr j =
      foldThr A k 1 j := by simp [CloseBounds.thr, binaryAffineCloseSpec]
  refine ⟨?_, rfl, rfl, fun j _ => (mode.round_securityProperties N).claimSoundness j,
    ?_, ?_, ?_, ?_, fun _ => BatchSchedule.power_isZeroEvading _, fun _ _ _ _ _ _ => trivial⟩
  · intro j hj
    rw [hthr]
    simpa only [binaryAffineCloseSpec, AffineMode.round_loss] using
      affine_decode_threshold (h.rounds j hj)
  · intro j hj
    rw [hthr]
    exact mode.round_mcaEstimate N j _ A k cfg.queries cert.round (h.rounds j hj)
  · intro j _
    rw [hthr]
    simp only [CloseSpec.support, binaryAffineCloseSpec, Nat.zero_sub, Nat.add_zero]
    exact FoldingRound.SupportedLift.full _ N.encoding j (2 ^ n - 1) (foldThr A k 1 j)
      (Nat.sub_add_cancel Nat.one_le_two_pow) h.card (mode.round_rowLiftCompat N h.card j)
      ((mode.round_securityProperties N).nonExceptionalWitnessLift j _ _)
  · intro j hj y
    rw [hthr]
    exact N.card_candidates_le_of_johnson h.card (h.foldList j hj) _
  · intro good hg
    rw [hthr, foldThr] at hg
    exact cfg.sampler.missCount_le N.D.carrier cfg.queries (A + k - 1) good (by omega)

/-- **The numerical hypotheses of a telescope give `Levels.Secure`.** -/
theorem BinaryAffineLevels.secure_toBounds [CharP F 2] {k kf n nf : ℕ} {N : NovelDomain F n}
    {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → (Ain : ℕ) → (cs : Ls.Certs) → Ls.Secure Ain cs →
      Ls.toLevels.Secure Ain (Ls.toBounds Ain cs) (Ls.errors Ain cs)
  | .nil _, _, _, _ => trivial
  | @BinaryAffineLevels.cons _ _ _ k' c' _ _ _ _ _ mode cfg rest, _, cs, h =>
    ⟨binaryAffineLevelSecurity mode _ _ _ cfg _ cs.1 h.1, rest.secure_toBounds _ cs.2 h.2⟩

variable {k n : ℕ} {N : NovelDomain F n}

/-- **The numerical hypotheses give `WhirSecurity`.** In characteristic two,
`BinaryAffineSecure P Ain cs` gives the hypotheses of the generic theorems for the bounds
`binaryAffineBounds P Ain cs`. -/
theorem binaryAffineSecure_whirSecurity [CharP F 2] (P : BinaryAffineParams F k N) {Ain : ℕ}
    {cs : BinaryAffineCerts P} (h : BinaryAffineSecure P Ain cs) :
    WhirSecurity (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
      (binaryAffineErrors P Ain cs) where
  levels := P.levels.secure_toBounds Ain cs.levels h.levels
  close := binaryAffineCloseSecurity _ _ _ _ _ _
    ((P.levels.outThr_toBounds Ain cs.levels).symm ▸ h.close)

end Security

/-! ## The extractor -/

section Extractor

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ} {N : NovelDomain F n}

/-- The extractor reverses each affine fold by decoding rows at the agreeing positions. -/
def binaryAffineExtract (P : BinaryAffineParams F k N) (Ain : ℕ) (cs : BinaryAffineCerts P)
    (x : LinearClaim F (k + n) × (wordSlot F N.D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec (binaryAffineWhirSpec P))) (w : Unit) :
    Fin (2 ^ (k + n)) → F :=
  whirExtract (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs) x tr w

/-- The specialized extractor agrees with `whirExtract` on every transcript. -/
theorem binaryAffineExtract_eq_whirExtract (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P)
    (x : LinearClaim F (k + n) × (wordSlot F N.D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec (binaryAffineWhirSpec P))) (w : Unit) :
    binaryAffineExtract P Ain cs x tr w =
      whirExtract (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs) x tr w :=
  rfl

/-- The computable knowledge state function uses the joint marking predicate only in proofs. -/
def binaryAffineKnowledgeStateFunction [CharP F 2] (P : BinaryAffineParams F k N)
    (Ain : ℕ) (cs : BinaryAffineCerts P) (h : BinaryAffineSecure P Ain cs) :
    (oracleVerifier (binaryAffineWhir P)).KnowledgeStateFunction (W := fun _ _ => Unit)
      (whirInRel N.code k Ain) (fun _ _ => whirOutRel P.close.terminalMode) :=
  whirKnowledgeStateFunction (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
    (binaryAffineErrors P Ain cs).mark (binaryAffineSecure_whirSecurity P h).terminal

/-- **The extractor of the state function is `binaryAffineExtract`**, along every transcript. -/
theorem binaryAffineKnowledgeStateFunction_extractAlong [CharP F 2]
    (P : BinaryAffineParams F k N) (Ain : ℕ) (cs : BinaryAffineCerts P)
    (h : BinaryAffineSecure P Ain cs)
    (x : LinearClaim F (k + n) × (wordSlot F N.D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec (binaryAffineWhirSpec P))) (w : Unit) :
    (binaryAffineKnowledgeStateFunction P Ain cs h).extractAlong x tr w =
      some (binaryAffineExtract P Ain cs x tr w) := by
  rw [binaryAffineExtract_eq_whirExtract]
  exact whirKnowledgeStateFunction_extractAlong _ _ (binaryAffineErrors P Ain cs).mark
    (binaryAffineSecure_whirSecurity P h).terminal x tr w

end Extractor

/-! ## Knowledge soundness -/

section Soundness

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F] [CharP F 2]
  {k n : ℕ} {N : NovelDomain F n}

omit [SampleableType F] [CharP F 2] in
/-- **The errors along a path** of binary-field affine WHIR sum to at most the closed form
`binaryAffineErrorSum`. -/
theorem binaryAffineRbrError_sum_le (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) (path : FreeM.Path (whirSpec (binaryAffineWhirSpec P))) :
    ∑ c ∈ challengeNodesOn oracleRoles (whirSpec (binaryAffineWhirSpec P)) path,
        whirRbrError (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
          (binaryAffineErrors P Ain cs) c ≤
      binaryAffineErrorSum P Ain cs :=
  (whirRbrError_sum_le _ _ _ path).trans (binaryAffineWhirErrorSum_le P Ain cs)

/-- The named state function satisfies the error bound at each challenge node. -/
theorem binaryAffineKnowledgeStateFunction_locallyBounded (P : BinaryAffineParams F k N)
    (Ain : ℕ) (cs : BinaryAffineCerts P) (h : BinaryAffineSecure P Ain cs) :
    KnowledgeStateFunction.LocallyBounded
      (binaryAffineKnowledgeStateFunction P Ain cs h)
      ⟨uniformDraw (whirSpec (binaryAffineWhirSpec P))⟩
      (whirRbrError (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
        (binaryAffineErrors P Ain cs)) :=
  whirKnowledgeStateFunction_locallyBounded _ _ _ (binaryAffineSecure_whirSecurity P h)

/-- **Round-by-round knowledge soundness of binary-field affine WHIR.** Under the hypotheses
`BinaryAffineSecure P Ain cs`, the verifier is round-by-round knowledge sound from
`whirInRel N.code k Ain` to `whirOutRel`, with the uniform sampler and the errors `whirRbrError`
from `binaryAffineErrors`. Along every path these errors sum to at most
`binaryAffineErrorSum` (`binaryAffineRbrError_sum_le`). -/
theorem binaryAffine_rbrKnowledgeSoundness (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) (h : BinaryAffineSecure P Ain cs) :
    (oracleVerifier (binaryAffineWhir P)).rbrKnowledgeSoundness (whirInRel N.code k Ain)
      (fun _ _ => whirOutRel P.close.terminalMode)
      (whirRbrError (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
        (binaryAffineErrors P Ain cs)) :=
  (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨_, binaryAffineKnowledgeStateFunction_locallyBounded P Ain cs h⟩

/-- **Knowledge soundness of binary-field affine WHIR with a measured extractor.** In
characteristic two, under `BinaryAffineSecure P Ain cs`, the verifier with uniform challenges is
classically knowledge sound from `whirInRel N.code k Ain` to every output relation that implies
`whirOutRel`, with the straight-line extractor `whirStraightLineExtractor` and the closed-form
error `binaryAffineErrorSum`. Every execution path of the extractor program costs at most
`whirExtractCostBound`. -/
theorem binaryAffine_nonAdaptiveKnowledgeSoundnessWithResources (P : BinaryAffineParams F k N)
    (Ain : ℕ) (cs : BinaryAffineCerts P) (h : BinaryAffineSecure P Ain cs)
    {ProverOut WitOut : OracleTranscript (whirSpec (binaryAffineWhirSpec P)) → Type}
    {DecodedWit : Type}
    (outputRelation : Set (OracleVerifier.Output (LinearClaim F P.nf × (Fin (2 ^ P.nf) → F))
      (wordSlot F P.Nf.D.carrier P.kf).bundle × DecodedWit))
    (houtRel : ∀ z ∈ outputRelation, whirOutRel P.close.terminalMode z.1 ())
    (dec : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (LinearClaim F P.nf × (Fin (2 ^ P.nf) → F))
        (wordSlot F P.Nf.D.carrier P.kf).bundle) DecodedWit) :
    (oracleVerifier (binaryAffineWhir P)).nonAdaptiveKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (whirSpec (binaryAffineWhirSpec P))⟩)
      {z | whirInRel N.code k Ain z.1 z.2} outputRelation dec
      (whirStraightLineExtractor (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
        (binaryAffineErrors P Ain cs).mark (binaryAffineSecure_whirSecurity P h).terminal)
      (binaryAffineErrorSum P Ain cs)
      (whirStraightLineProgram (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
        (binaryAffineErrors P Ain cs).mark (binaryAffineSecure_whirSecurity P h).terminal)
      (fun _ tr => whirExtractCostBound (binaryAffineWhirSpec P) tr) :=
  have h' := whir_nonAdaptiveKnowledgeSoundnessWithResources_le (binaryAffineWhirSpec P)
    (binaryAffineBounds P Ain cs) (binaryAffineErrors P Ain cs)
    (binaryAffineSecure_whirSecurity P h) outputRelation houtRel dec
  ⟨AdversaryModel.knowledgeSoundnessWith_mono h'.1 (binaryAffineWhirErrorSum_le P Ain cs), h'.2⟩

/-- **Fiat–Shamir knowledge soundness of binary-field affine WHIR.** In characteristic two, under
`BinaryAffineSecure P Ain cs`, if every node error `whirRbrError` is at most `e` and every path
meets at most `m` challenges, then the Fiat–Shamir transform of the plain verifier has one
extractor with error `(Q + m) * e` at every budget `Q`, for every output relation that implies
`whirOutRel`. This is `whir_fiatShamir_knowledgeSoundness` at the bounds `binaryAffineBounds`. -/
theorem binaryAffine_fiatShamir_knowledgeSoundness (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) (h : BinaryAffineSecure P Ain cs)
    [∀ c, SampleableType (challengeSpec plainRoles (whirSpec (binaryAffineWhirSpec P)).toPlain c)]
    [DecidableEq (ChallengeNode plainRoles (whirSpec (binaryAffineWhirSpec P)).toPlain)]
    [DecidableEq (LinearClaim F (k + n) × (wordSlot F N.D.carrier k).bundle.Data)]
    {DecodedWit : Type}
    {outputRelation : Set (OracleVerifier.Output (LinearClaim F P.nf × (Fin (2 ^ P.nf) → F))
      (wordSlot F P.Nf.D.carrier P.kf).bundle × DecodedWit)}
    (houtRel : ∀ z ∈ outputRelation, whirOutRel P.close.terminalMode z.1 ())
    {counts : ℕ ⊕ (PEmpty.{1} ⊕ ((LinearClaim F (k + n) × (wordSlot F N.D.carrier k).bundle.Data) ×
      ChallengeNode plainRoles (whirSpec (binaryAffineWhirSpec P)).toPlain)) → Prop}
    [DecidablePred counts]
    {ProverOut WitOut : Transcript (ProtocolSpec.narg
      (FreeM.Path (whirSpec (binaryAffineWhirSpec P)).toPlain)) → Type}
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (dec : LinearClaim F (k + n) × (wordSlot F N.D.carrier k).bundle.Data →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (FreeM.Path (whirSpec (binaryAffineWhirSpec P)).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
        (OracleVerifier.Output (LinearClaim F P.nf × (Fin (2 ^ P.nf) → F))
          (wordSlot F P.Nf.D.carrier P.kf).bundle) DecodedWit)
    {e : ℝ≥0∞} {m : ℕ} (hcounts : ∀ key, counts (.inr (.inr key)))
    (hε : ∀ c, whirRbrError (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
      (binaryAffineErrors P Ain cs) c ≤ e)
    (hcount : ∀ path,
      (challengeNodesOn oracleRoles (whirSpec (binaryAffineWhirSpec P)) path).card ≤ m) :
    NARG.Verifier.knowledgeSoundness (oracleVerifier (binaryAffineWhir P)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel N.code k Ain z.1 z.2} outputRelation dec
      (fun q => (q + m : ℕ) * e) :=
  whir_fiatShamir_knowledgeSoundness (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
    (binaryAffineErrors P Ain cs) (binaryAffineSecure_whirSecurity P h) houtRel world dec
    hcounts hε hcount

section MeasuredTransfers

open OracleSpec

variable (P : BinaryAffineParams F k N) (Ain : ℕ) (cs : BinaryAffineCerts P)
  (h : BinaryAffineSecure P Ain cs)
  [∀ c, SampleableType (challengeSpec plainRoles (whirSpec (binaryAffineWhirSpec P)).toPlain c)]
  [DecidableEq (ChallengeNode plainRoles (whirSpec (binaryAffineWhirSpec P)).toPlain)]
  [DecidableEq (ExtractInput F N.D k n)]
  {DecodedWit : Type}
  {outputRelation : Set (ExtractOutput (binaryAffineWhirSpec P) × DecodedWit)}
  (houtRel : ∀ z ∈ outputRelation, whirOutRel P.close.terminalMode z.1 ())
  {counts : ℕ ⊕ (PEmpty.{1} ⊕ (ExtractInput F N.D k n ×
    ChallengeNode plainRoles (whirSpec (binaryAffineWhirSpec P)).toPlain)) → Prop}
  [DecidablePred counts]
  (world : StatefulOracle unifSpec whirAmbient) [Nonempty world.State]
  {e : ℝ≥0∞} {m moves : ℕ} (hcounts : ∀ key, counts (.inr (.inr key)))
  (hε : ∀ c, whirRbrError (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
    (binaryAffineErrors P Ain cs) c ≤ e)
  (hcount : ∀ path, (challengeNodesOn oracleRoles (whirSpec (binaryAffineWhirSpec P))
    path).card ≤ m)
  (hmoves : ∀ tr : OracleTranscript (whirSpec (binaryAffineWhirSpec P)),
    (completeSpine oracleRoles tr).length ≤ moves)

include houtRel hcounts hε hcount hmoves

/-- With node error at most `e` and at most `m` challenges, the SR extractor has error
`(Q + m) * e` at budget `Q`. The extractor costs at most `whirMoveBudget` for `moves` moves. -/
theorem binaryAffine_srKnowledgeSoundnessWithResources
    {Payload : ExtractInput F N.D k n → FreeM.Path (whirSpec (binaryAffineWhirSpec P)).toPlain →
      Type}
    {statement : SROutcome whirAmbient (ExtractInput F N.D k n)
      (whirSpec (binaryAffineWhirSpec P)).toPlain Payload
      (ExtractOutput (binaryAffineWhirSpec P)) → Option (ExtractOutput (binaryAffineWhirSpec P))}
    {witness : ∀ stmt path,
      TranscriptAt plainRoles (whirSpec (binaryAffineWhirSpec P)).toPlain path →
      ExtractOutput (binaryAffineWhirSpec P) → Payload stmt path → Option DecodedWit}
    {WitOut : ExtractInput F N.D k n → FreeM.Path (whirSpec (binaryAffineWhirSpec P)).toPlain →
      Type}
    {readWitness : ∀ stmt path, ExtractOutput (binaryAffineWhirSpec P) → DecodedWit →
      WitOut stmt path} :
    (oracleVerifier (binaryAffineWhir P)).toPlain.srKnowledgeSoundnessWithResources
      (Out := Payload) world counts
      {z | whirInRel N.code k Ain z.1 z.2} outputRelation statement witness readWitness
      (whirSRExtractor (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
        (binaryAffineErrors P Ain cs).mark (binaryAffineSecure_whirSecurity P h).terminal world)
      (fun Q => (Q + m : ℕ) * e)
      (whirSRProgram (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
        (binaryAffineErrors P Ain cs).mark (binaryAffineSecure_whirSecurity P h).terminal)
      (fun _ _ => whirMoveBudget (binaryAffineWhirSpec P) moves) :=
  whir_srKnowledgeSoundnessWithResources (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
    (binaryAffineErrors P Ain cs) (binaryAffineSecure_whirSecurity P h) houtRel
    world hcounts hε hcount hmoves

/-- The Fiat–Shamir extractor has error `(Q + m) * e` at budget `Q`. In addition to the
decoding budget `whirMoveBudget`, it charges for at most `m` reads from the verifier log. -/
theorem binaryAffine_fiatShamir_knowledgeSoundnessWithResources
    {ProverOut WitOut : Transcript (ProtocolSpec.narg
      (FreeM.Path (whirSpec (binaryAffineWhirSpec P)).toPlain)) → Type}
    (dec : ExtractInput F N.D k n →
      Extractor.OutputDecoder
        (protocol := ProtocolSpec.narg (FreeM.Path (whirSpec (binaryAffineWhirSpec P)).toPlain))
        (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
        (ExtractOutput (binaryAffineWhirSpec P)) DecodedWit)
    (readCost : CompPoly.ArithmeticCost) :
    NARG.Verifier.knowledgeSoundnessWithResources
      (oracleVerifier (binaryAffineWhir P)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel N.code k Ain z.1 z.2} outputRelation dec
      (whirFiatShamirExtractor (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
        (binaryAffineErrors P Ain cs).mark (binaryAffineSecure_whirSecurity P h).terminal world)
      (fun Q => (Q + m : ℕ) * e)
      (FiatShamir.extractorProgram readCost
        (whirSRProgram (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
          (binaryAffineErrors P Ain cs).mark (binaryAffineSecure_whirSecurity P h).terminal))
      (fun _ _ => m • readCost + whirMoveBudget (binaryAffineWhirSpec P) moves) :=
  whir_fiatShamir_knowledgeSoundnessWithResources (binaryAffineWhirSpec P)
    (binaryAffineBounds P Ain cs) (binaryAffineErrors P Ain cs)
    (binaryAffineSecure_whirSecurity P h) houtRel world dec hcounts hε hcount
    hmoves readCost

end MeasuredTransfers

end Soundness

end Whir
