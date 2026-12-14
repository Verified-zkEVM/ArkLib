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
(`Whir.binaryAffineWhir`) from numerical certificates. It instantiates the bounds and the
hypotheses of the generic theorems (`Whir.whir_rbrKnowledgeSoundness` and its corollaries) with
the binary-field components:

* the mutual correlated agreement error of each fold round is the free-threshold count of
  [CWYZ26] (`ReedSolomon.freeAffineCount`), at the persistence threshold, multiplicity and degree
  budgets of a certificate `Whir.RoundCert`;
* the candidate lists are bounded by the Johnson bound for interleaved Reed–Solomon codes
  (`ReedSolomon.card_interleavedAgreementList_code_le_johnson`);
* the out-of-domain sample has the collision bound of the novel basis
  (`OutOfDomainSample.novelBasis_collisionBound`);
* the positions miss with the density bound of `PositionSampler.iid` and `PositionSampler.dedup`;
* the power schedule is zero evading (`BatchSchedule.power_isZeroEvading`).

The error of the protocol is then the closed form `Whir.binaryAffineErrorSum`, a sum over the
levels and the closing stage of the counts above.

## Main definitions

* `Whir.RoundCert`, `Whir.BinaryAffineLevelCert`, `Whir.BinaryAffineCloseCert`,
  `Whir.BinaryAffineCerts`: the numerical certificates.
* `Whir.AffineMode.foldErr`: the error of a fold round from the free-threshold count.
* `Whir.JohnsonListBound`: the Johnson condition on a list size.
* `Whir.BinaryAffineSecure`: the numerical hypotheses of knowledge soundness.
* `Whir.binaryAffineBounds`: the bounds of the generic theorems.
* `Whir.binaryAffineErrorSum`: the closed-form error.
* `Whir.binaryAffineExtract`, `Whir.binaryAffineKnowledgeStateFunction`: the extractor and the
  state function.
* `Whir.RoundCert.check`: a Boolean certificate check, sound for `FreeThresholdParams`.

## Main statements

* `Whir.binaryAffineSecure_whirSecurity`: the numerical hypotheses give `WhirSecurity`.
* `Whir.binaryAffineWhirErrorSum_le`: the generic error sum is at most `binaryAffineErrorSum`.
* `Whir.binaryAffine_rbrKnowledgeSoundness`: round-by-round knowledge soundness.
* `Whir.binaryAffine_classicalKnowledgeSoundnessWithResources`: knowledge soundness with the
  measured straight-line extractor and the error `binaryAffineErrorSum`.
* `Whir.binaryAffine_fiatShamir_knowledgeSoundness`: knowledge soundness of the Fiat–Shamir
  transform.
* `Whir.binaryAffineKnowledgeStateFunction_extractAlong`: the extractor of the state function is
  `binaryAffineExtract`.

## Implementation notes

* **The equal-degree round.** The generic theorems use the bound `McaBoundAt` at each
  pre-challenge. The affine round has a trivial pre-challenge, so its joint bound is a
  bound at each pre-challenge (`FoldingRound.McaBoundAt.of_subsingleton`). The equal-degree round
  draws its pre-challenge `θ` from the field, and this module derives the bound at each `θ` from
  the joint bound by `Whir.mcaBoundAt_of_mcaBound`, at the cost of a factor `|F|`. The error of
  that mode is therefore `|F|` times the joint error, a weak bound that a direct per-`θ` analysis
  would improve.
* **Computability.** The errors are extended nonnegative reals, and their arithmetic is
  noncomputable in Mathlib. The bounds `binaryAffineBounds` and the state function are therefore
  noncomputable. The extractor reads only the encodings and the thresholds of the bounds, so the
  extractor `binaryAffineExtract` uses the computable bounds `binaryAffineExtractBounds`, which have
  the same encodings and thresholds and zero errors (`binaryAffineExtract_eq_whirExtract`).
* **Certificates.** A round certificate fixes the persistence threshold `B`, the multiplicity `m`
  and the degree budgets `D` and `M` of the interpolation of [CWYZ26]. `RoundCert.check` tests a
  certificate in closed form with `ReedSolomon.checkIntegerAffineParams`, so a concrete
  certificate is checked by `decide`. `RoundCert.freeThresholdParams_of_checkAffineFoldRound`
  connects the per-round check `ReedSolomon.checkAffineFoldRound` of concrete parameter sets.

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

open Interactive Interactive.Choreo OracleComp PFunctor ReedSolomon
open scoped ENNReal

/-! ## Certificates -/

/-- **The certificate of one fold round**: the persistence threshold `B`, the multiplicity `m`,
the `(Y, Z)`-degree budget `D` and the `Z`-degree budget `M` of the free-threshold count of
[CWYZ26] (`ReedSolomon.FreeThresholdParams`). -/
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
  /-- The certificates of the fold rounds, in the order of the rounds. -/
  rounds : List RoundCert
  /-- The list sizes of the inputs of the fold rounds, in the order of the rounds. -/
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
  /-- The certificates of the fold rounds, in the order of the rounds. -/
  rounds : List RoundCert
  /-- The list sizes of the inputs of the fold rounds, in the order of the rounds. -/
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
at the threshold `foldThr Ain k 1 j` of its round. -/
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
on a domain of `n` points and the degree bound `d`. -/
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

/-- **The error of a fold round of a mode** over a field of `q` elements, on a domain of `n`
points, at the degree bound `d` and the threshold `A`, from the certificate `r`. For the
affine round it is `affineCountError`. For the equal-degree round it is `q` times the joint error
`freeAffineCount / q ^ 2 + johnsonFloor / q` of
`ReedSolomon.interleavedEqualDegreeMcaError_le_of_freeThresholdParams`; see the implementation
notes. -/
noncomputable def AffineMode.foldErr (mode : AffineMode) (q n d A : ℕ) (r : RoundCert) :
    ℝ≥0∞ :=
  match mode with
  | .affine => affineCountError q n d A r
  | .equalDegree => q * ENNReal.ofReal ((freeAffineCount q n d A r.D r.M r.B : ℝ) / (q : ℝ) ^ 2 +
      (johnsonFloor n d A : ℝ) / q)

/-- **The miss error of the positions**: `s` positions on a domain of `n` points all fall in a set
of at most `g` points with probability at most `(g / n) ^ s`. -/
noncomputable def binaryAffineMissErr (n s g : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((g : ℝ) / n) ^ s)

/-- **The out-of-domain error** of the novel-basis sample of messages of `2 ^ c` coefficients
over a field of `q` elements, for a list of `L` candidates: no error with no sample, the collision
bound `choose L 2 * (2 ^ c - 1) ^ s / q ^ s` of a block of `s` samples, and `s` times the bound
`choose L 2 * (2 ^ c - 1) / q` of one sample for a sequence. -/
noncomputable def binaryAffineOodErr (q c L : ℕ) : OodMode → ℝ≥0∞
  | .none => 0
  | .block s => ENNReal.ofReal (((L.choose 2 * (2 ^ c - 1) ^ s : ℕ) : ℝ) / (q : ℝ) ^ s)
  | .seq s => s * ENNReal.ofReal (((L.choose 2 * (2 ^ c - 1) : ℕ) : ℝ) / q)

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
  /-- Every fold round has free-threshold parameters. -/
  rounds : ∀ j < k, FreeThresholdParams (Fintype.card N₀.D.carrier) (2 ^ (k' + c') - 1)
    (foldThr Ain k 1 j) (cert.round j).B (cert.round j).m (cert.round j).D (cert.round j).M
  /-- The input lists of the fold rounds satisfy the Johnson condition. -/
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
  /-- Every fold round has free-threshold parameters. -/
  rounds : ∀ j < k, FreeThresholdParams (Fintype.card N.D.carrier) (2 ^ n - 1)
    (foldThr A k 1 j) (cert.round j).B (cert.round j).m (cert.round j).D (cert.round j).M
  /-- The input lists of the fold rounds satisfy the Johnson condition. -/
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

/-- **The bounds of a level with given errors**: the novel-basis encoding of the old domain, the
degree bound `2 ^ (k' + c') - 1`, the list sizes of the certificate, and the fold and miss
errors `foldErr` and `missErr`. -/
def binaryAffineLevelBoundsWith (mode : AffineMode) (k : ℕ) {k' c' : ℕ}
    (N₀ : NovelDomain F (k' + c')) (N₁ : NovelDomain F c') (cfg : BinaryAffineLevelConfig)
    (Ain : ℕ) (cert : BinaryAffineLevelCert) (foldErr : ℕ → ℝ≥0∞) (missErr : ℝ≥0∞) :
    LevelBounds (binaryAffineLevelSpec mode k N₀ N₁ cfg) Ain cert.Aout where
  E := N₀.encoding
  d := 2 ^ (k' + c') - 1
  foldErr := foldErr
  foldList := cert.foldListAt
  listSize := cert.listSize
  missErr := missErr

/-- **The bounds of a level**: `binaryAffineLevelBoundsWith` with the fold error
`AffineMode.foldErr` of each round and the miss error `binaryAffineMissErr` below the read
threshold `Ain + k`. -/
noncomputable def binaryAffineLevelBounds (mode : AffineMode) (k : ℕ) {k' c' : ℕ}
    (N₀ : NovelDomain F (k' + c')) (N₁ : NovelDomain F c') (cfg : BinaryAffineLevelConfig)
    (Ain : ℕ) (cert : BinaryAffineLevelCert) :
    LevelBounds (binaryAffineLevelSpec mode k N₀ N₁ cfg) Ain cert.Aout :=
  binaryAffineLevelBoundsWith mode k N₀ N₁ cfg Ain cert
    (fun j => mode.foldErr (Fintype.card F) (Fintype.card N₀.D.carrier) (2 ^ (k' + c') - 1)
      (foldThr Ain k 1 j) (cert.round j))
    (binaryAffineMissErr (Fintype.card N₀.D.carrier) cfg.queries (Ain + k - 1))

/-- **The bounds of the closing stage with given errors**: the novel-basis encoding of the domain,
the degree bound `2 ^ n - 1`, the list sizes of the certificate, and the errors `foldErr` and
`missErr`. -/
def binaryAffineCloseBoundsWith (mode : AffineMode) (k : ℕ) {n : ℕ} (N : NovelDomain F n)
    (cfg : BinaryAffineCloseConfig) (A : ℕ) (cert : BinaryAffineCloseCert)
    (foldErr : ℕ → ℝ≥0∞) (missErr : ℝ≥0∞) : CloseBounds (binaryAffineCloseSpec mode k N cfg) A where
  E := N.encoding
  d := 2 ^ n - 1
  foldErr := foldErr
  foldList := cert.foldListAt
  missErr := missErr

/-- **The bounds of the closing stage**: `binaryAffineCloseBoundsWith` with the fold error
`AffineMode.foldErr` of each round and the miss error below the read threshold `A + k`. -/
noncomputable def binaryAffineCloseBounds (mode : AffineMode) (k : ℕ) {n : ℕ}
    (N : NovelDomain F n) (cfg : BinaryAffineCloseConfig) (A : ℕ) (cert : BinaryAffineCloseCert) :
    CloseBounds (binaryAffineCloseSpec mode k N cfg) A :=
  binaryAffineCloseBoundsWith mode k N cfg A cert
    (fun j => mode.foldErr (Fintype.card F) (Fintype.card N.D.carrier) (2 ^ n - 1)
      (foldThr A k 1 j) (cert.round j))
    (binaryAffineMissErr (Fintype.card N.D.carrier) cfg.queries (A + k - 1))

/-- **The bounds of a telescope** from the threshold `Ain`: `binaryAffineLevelBounds` at every
level. -/
noncomputable def BinaryAffineLevels.toBounds {k kf n nf : ℕ} {N : NovelDomain F n}
    {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → (Ain : ℕ) → Ls.Certs → Ls.toLevels.Bounds Ain
  | .nil _, _, _ => ()
  | @BinaryAffineLevels.cons _ _ k _ _ _ _ N₀ N₁ _ mode cfg rest, Ain, cs =>
    ⟨cs.1.Aout, binaryAffineLevelBounds mode k N₀ N₁ cfg Ain cs.1,
      rest.toBounds cs.1.Aout cs.2⟩

/-- **The extraction bounds of a telescope**: the bounds of `BinaryAffineLevels.toBounds` with
zero errors. The extractor reads only their encodings and thresholds, which are those of
`toBounds`, and they are computable. -/
def BinaryAffineLevels.toExtractBounds {k kf n nf : ℕ} {N : NovelDomain F n}
    {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → (Ain : ℕ) → Ls.Certs → Ls.toLevels.Bounds Ain
  | .nil _, _, _ => ()
  | @BinaryAffineLevels.cons _ _ k _ _ _ _ N₀ N₁ _ mode cfg rest, Ain, cs =>
    ⟨cs.1.Aout, binaryAffineLevelBoundsWith mode k N₀ N₁ cfg Ain cs.1 (fun _ => 0) 0,
      rest.toExtractBounds cs.1.Aout cs.2⟩

/-- The bounds of a telescope end at the threshold `BinaryAffineLevels.outThr`. -/
theorem BinaryAffineLevels.outThr_toBounds {k kf n nf : ℕ} {N : NovelDomain F n}
    {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → (Ain : ℕ) → (cs : Ls.Certs) →
      Ls.toLevels.outThr Ain (Ls.toBounds Ain cs) = Ls.outThr Ain cs
  | .nil _, _, _ => rfl
  | @BinaryAffineLevels.cons _ _ _ k' c' _ _ _ _ _ _ _ rest, _, cs => rest.outThr_toBounds _ cs.2

/-- The extraction bounds of a telescope end at the threshold `BinaryAffineLevels.outThr`. -/
theorem BinaryAffineLevels.outThr_toExtractBounds {k kf n nf : ℕ} {N : NovelDomain F n}
    {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → (Ain : ℕ) → (cs : Ls.Certs) →
      Ls.toLevels.outThr Ain (Ls.toExtractBounds Ain cs) = Ls.outThr Ain cs
  | .nil _, _, _ => rfl
  | @BinaryAffineLevels.cons _ _ _ k' c' _ _ _ _ _ _ _ rest, _, cs =>
    rest.outThr_toExtractBounds _ cs.2

variable {k n : ℕ} {N : NovelDomain F n}

/-- **The bounds of binary-field affine WHIR** from the threshold `Ain` of the first word: the
bounds of the levels and of the closing stage. -/
noncomputable def binaryAffineBounds (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) : WhirBounds (binaryAffineWhirSpec P) Ain where
  levels := P.levels.toBounds Ain cs.levels
  close := binaryAffineCloseBounds P.closeMode P.kf P.Nf P.close _ cs.close

/-- **The extraction bounds of binary-field affine WHIR**: the bounds of `binaryAffineBounds` with
zero errors. They are computable. -/
def binaryAffineExtractBounds (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) : WhirBounds (binaryAffineWhirSpec P) Ain where
  levels := P.levels.toExtractBounds Ain cs.levels
  close := binaryAffineCloseBoundsWith P.closeMode P.kf P.Nf P.close _ cs.close (fun _ => 0) 0

end Bounds

/-! ## The closed-form error -/

section ErrorSum

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The closed-form error of a level** of `k` rounds from the threshold `Ain`: the fold errors
`AffineMode.foldErr` with the claim errors `2 L / q` of the fold lists, the out-of-domain error,
the miss error and the batching error, where `q = |F|`. -/
noncomputable def binaryAffineLevelErrorSum (mode : AffineMode) (k : ℕ) {k' c' : ℕ}
    (N₀ : NovelDomain F (k' + c')) (cfg : BinaryAffineLevelConfig) (Ain : ℕ)
    (cert : BinaryAffineLevelCert) : ℝ≥0∞ :=
  ∑ j : Fin k, (mode.foldErr (Fintype.card F) (Fintype.card N₀.D.carrier) (2 ^ (k' + c') - 1)
      (foldThr Ain k 1 j) (cert.round j) + (cert.foldListAt j : ℝ≥0∞) * 2 / Fintype.card F) +
    binaryAffineOodErr (Fintype.card F) (k' + c') cert.listSize cfg.oodMode +
    binaryAffineMissErr (Fintype.card N₀.D.carrier) cfg.queries (Ain + k - 1) +
    binaryAffineBatchErr (Fintype.card F) cfg.arity cert.listSize

/-- **The closed-form error of the closing stage** of `k` rounds from the threshold `A`: the fold
errors with the claim errors of the fold lists, the miss error, and in the batched mode the
error `(t - 1) / q` of the power schedule of arity `t`. -/
noncomputable def binaryAffineCloseErrorSum (mode : AffineMode) (k : ℕ) {n : ℕ}
    (N : NovelDomain F n) (cfg : BinaryAffineCloseConfig) (A : ℕ)
    (cert : BinaryAffineCloseCert) : ℝ≥0∞ :=
  ∑ j : Fin k, (mode.foldErr (Fintype.card F) (Fintype.card N.D.carrier) (2 ^ n - 1)
      (foldThr A k 1 j) (cert.round j) + (cert.foldListAt j : ℝ≥0∞) * 2 / Fintype.card F) +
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

/-- **The closed-form error of binary-field affine WHIR** from the threshold `Ain`: the errors of
the levels, then the error of the closing stage at the threshold of the last word. Every term is
explicit: the free-threshold counts `freeAffineCount` of the fold rounds, the claim errors of the
fold lists, the novel-basis collision errors, the density miss errors and the power-schedule
errors. -/
noncomputable def binaryAffineErrorSum (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) : ℝ≥0∞ :=
  P.levels.errorSum Ain cs.levels +
    binaryAffineCloseErrorSum P.closeMode P.kf P.Nf P.close (P.levels.outThr Ain cs.levels)
      cs.close

/-- **The generic error sum is at most the closed form.** The sum `whirErrorSum` of the errors of
the bounds `binaryAffineBounds` is at most `binaryAffineErrorSum`. -/
theorem binaryAffineWhirErrorSum_le (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) :
    whirErrorSum (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs) ≤
      binaryAffineErrorSum P Ain cs := by
  sorry

end ErrorSum

/-! ## The components of the security hypotheses -/

/-- **A joint bound gives a bound at each pre-challenge**, at the cost of the factor
`|PreChal|`: the exceptional challenges at one pre-challenge are among the exceptional pairs. -/
theorem mcaBoundAt_of_mcaBound {F : Type} [Field F] {ι : Type} {c : ℕ} {R : FoldingRound F ι c}
    {dom : ι ↪ F} {j d A : ℕ} {ε : ℝ≥0∞} (h : R.McaBound dom j d A ε) :
    R.McaBoundAt dom j d A (Fintype.card R.PreChal * ε) := by
  sorry

section Components

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The bound at each pre-challenge of the rounds over the novel basis.** In characteristic
two, free-threshold parameters at the domain size, the degree bound `d` and the threshold `A` give
the bound `McaBoundAt` of every mode with the error `AffineMode.foldErr`. -/
theorem AffineMode.round_mcaBoundAt [CharP F 2] (mode : AffineMode) {c : ℕ}
    (N : NovelDomain F c) (j d A : ℕ) (r : RoundCert)
    (h : FreeThresholdParams (Fintype.card N.D.carrier) d A r.B r.m r.D r.M) :
    (mode.round F N.D.carrier c N.mulX).McaBoundAt N.dom j d A
      (mode.foldErr (Fintype.card F) (Fintype.card N.D.carrier) d A r) := by
  cases mode
  · have hm := (AffineMode.round_securityProperties AffineMode.affine N).mca j d A
    have : Subsingleton (FoldingRound.affine F N.D.carrier c N.mulX).PreChal :=
      inferInstanceAs (Subsingleton PUnit)
    exact FoldingRound.McaBoundAt.of_subsingleton
      (R := FoldingRound.affine F N.D.carrier c N.mulX)
      fun f => (hm f).trans (interleavedAffineMcaError_le_freeAffineCount N.dom (2 ^ j) h)
  · have hm := (AffineMode.round_securityProperties AffineMode.equalDegree N).mca j d A
    exact mcaBoundAt_of_mcaBound (R := FoldingRound.equalDegreeAffine F N.D.carrier c N.mulX)
      fun f => (hm f).trans
        (interleavedEqualDegreeMcaError_le_of_freeThresholdParams N.dom (2 ^ j) h)

/-- **The row lift of the rounds over the novel basis.** In characteristic two, if the domain has
room for the message, every mode satisfies `RowLiftCompat` for the novel-basis encoding at the
degree bound `2 ^ c - 1`. -/
theorem AffineMode.round_rowLiftCompat [CharP F 2] (mode : AffineMode) {c : ℕ}
    (N : NovelDomain F c) (hcard : 2 ^ c ≤ Fintype.card N.D.carrier) (j : ℕ) :
    (mode.round F N.D.carrier c N.mulX).RowLiftCompat N.encoding j (2 ^ c - 1) := by
  sorry

/-- **The Johnson bound on the candidates of a novel-basis code.** If the domain has room for the
message and the Johnson condition holds at the threshold `A` and the list size `L`, then every
word has at most `L` candidates. The candidates are interleaved codewords of the Reed–Solomon code
of degree at most `2 ^ c - 1`, so this is
`ReedSolomon.card_interleavedAgreementList_code_le_johnson`. -/
theorem NovelDomain.card_candidates_le_of_johnson {c : ℕ} (N : NovelDomain F c)
    (hcard : 2 ^ c ≤ Fintype.card N.D.carrier) {k A L : ℕ}
    (h : JohnsonListBound (Fintype.card N.D.carrier) (2 ^ c - 1) A L)
    (f : N.D.carrier → Fin (2 ^ k) → F) : (candidates N.code k A f).card ≤ L := by
  sorry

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
  sorry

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

/-- **The numerical hypotheses of a level give `LevelSecurity`.** In characteristic two, a level
certificate that satisfies `BinaryAffineLevelCert.Secure` gives the hypotheses of the generic
theorem for the bounds `binaryAffineLevelBounds`. -/
theorem binaryAffineLevelSecurity [CharP F 2] (mode : AffineMode) (k : ℕ) {k' c' : ℕ}
    (N₀ : NovelDomain F (k' + c')) (N₁ : NovelDomain F c') (cfg : BinaryAffineLevelConfig)
    (Ain : ℕ) (cert : BinaryAffineLevelCert) (h : cert.Secure k N₀ N₁ cfg Ain) :
    LevelSecurity (binaryAffineLevelSpec mode k N₀ N₁ cfg)
      (binaryAffineLevelBounds mode k N₀ N₁ cfg Ain cert) where
  encoding := rfl
  dom := rfl
  degree := Nat.sub_add_cancel Nat.one_le_two_pow
  card := h.card
  claimSoundness j _ := (mode.round_securityProperties N₀).claimSoundness j
  mca j hj := by
    rw [binaryAffineLevelBounds_thr]
    exact mode.round_mcaBoundAt N₀ j _ _ (cert.round j) (h.rounds j hj)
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
  coversIdx := fun _ => List.mem_singleton_self _
  collision := OutOfDomainSample.novelBasis_collisionBound _ _ _ _
  miss good hg := by
    rw [binaryAffineLevelBounds_thr, foldThr] at hg
    exact cfg.sampler.missCount_le N₀.D.carrier cfg.queries (Ain + k - 1) good (by omega)
  zeroEvading := BatchSchedule.power_isZeroEvading _
  reachable _ _ := trivial

/-- **The numerical hypotheses of the closing stage give `CloseSecurity`.** In characteristic
two, a certificate that satisfies `BinaryAffineCloseCert.Secure` gives the hypotheses of the
generic theorem for the bounds `binaryAffineCloseBounds`. -/
theorem binaryAffineCloseSecurity [CharP F 2] (mode : AffineMode) (k : ℕ) {n : ℕ}
    (N : NovelDomain F n) (cfg : BinaryAffineCloseConfig) (A : ℕ)
    (cert : BinaryAffineCloseCert) (h : cert.Secure k N A) :
    CloseSecurity (binaryAffineCloseSpec mode k N cfg)
      (binaryAffineCloseBounds mode k N cfg A cert) := by
  sorry

/-- **The numerical hypotheses of a telescope give `Levels.Secure`.** -/
theorem BinaryAffineLevels.secure_toBounds [CharP F 2] {k kf n nf : ℕ} {N : NovelDomain F n}
    {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → (Ain : ℕ) → (cs : Ls.Certs) → Ls.Secure Ain cs →
      Ls.toLevels.Secure Ain (Ls.toBounds Ain cs)
  | .nil _, _, _, _ => trivial
  | @BinaryAffineLevels.cons _ _ _ k' c' _ _ _ _ _ mode cfg rest, _, cs, h =>
    ⟨binaryAffineLevelSecurity mode _ _ _ cfg _ cs.1 h.1, rest.secure_toBounds _ cs.2 h.2⟩

variable {k n : ℕ} {N : NovelDomain F n}

/-- **The numerical hypotheses give `WhirSecurity`.** In characteristic two,
`BinaryAffineSecure P Ain cs` gives the hypotheses of the generic theorems for the bounds
`binaryAffineBounds P Ain cs`. -/
theorem binaryAffineSecure_whirSecurity [CharP F 2] (P : BinaryAffineParams F k N) {Ain : ℕ}
    {cs : BinaryAffineCerts P} (h : BinaryAffineSecure P Ain cs) :
    WhirSecurity (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs) where
  levels := P.levels.secure_toBounds Ain cs.levels h.levels
  close := binaryAffineCloseSecurity _ _ _ _ _ _
    ((P.levels.outThr_toBounds Ain cs.levels).symm ▸ h.close)

end Security

/-! ## The extractor -/

section Extractor

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k n : ℕ} {N : NovelDomain F n}

/-- **The extractor of binary-field affine WHIR**: `whirExtract` with the computable extraction
bounds `binaryAffineExtractBounds`. It decodes each fold round by search over the field elements
`elems`. -/
def binaryAffineExtract (P : BinaryAffineParams F k N) (Ain : ℕ) (cs : BinaryAffineCerts P)
    (elems : List F) (x : LinearClaim F (k + n) × (wordSlot F N.D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec (binaryAffineWhirSpec P))) (w : Unit) :
    Fin (2 ^ (k + n)) → F :=
  whirExtract (binaryAffineWhirSpec P) (binaryAffineExtractBounds P Ain cs) elems x tr w

/-- **The extractor reads only encodings and thresholds**: `binaryAffineExtract` is
`whirExtract` with the bounds `binaryAffineBounds`. -/
theorem binaryAffineExtract_eq_whirExtract (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) (elems : List F)
    (x : LinearClaim F (k + n) × (wordSlot F N.D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec (binaryAffineWhirSpec P))) (w : Unit) :
    binaryAffineExtract P Ain cs elems x tr w =
      whirExtract (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs) elems x tr w := by
  sorry

/-- **The state function of binary-field affine WHIR**: `whirKnowledgeStateFunction` with the
bounds `binaryAffineBounds` and the hypotheses of `binaryAffineSecure_whirSecurity`. It is
noncomputable only because the bounds carry extended real errors; its extractor is the computable
`binaryAffineExtract` (`binaryAffineKnowledgeStateFunction_extractAlong`). -/
noncomputable def binaryAffineKnowledgeStateFunction [CharP F 2] (P : BinaryAffineParams F k N)
    (Ain : ℕ) (cs : BinaryAffineCerts P) (h : BinaryAffineSecure P Ain cs) (elems : List F)
    (helems : ∀ a, a ∈ elems) :
    (oracleVerifier (binaryAffineWhir P)).KnowledgeStateFunction (W := fun _ _ => Unit)
      (whirInRel N.code k Ain) (fun _ _ => whirOutRel P.close.terminalMode) :=
  whirKnowledgeStateFunction (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
    (binaryAffineSecure_whirSecurity P h) elems helems

/-- **The extractor of the state function is `binaryAffineExtract`**, along every transcript. -/
theorem binaryAffineKnowledgeStateFunction_extractAlong [CharP F 2]
    (P : BinaryAffineParams F k N) (Ain : ℕ) (cs : BinaryAffineCerts P)
    (h : BinaryAffineSecure P Ain cs) (elems : List F) (helems : ∀ a, a ∈ elems)
    (x : LinearClaim F (k + n) × (wordSlot F N.D.carrier k).bundle.Data)
    (tr : OracleTranscript (whirSpec (binaryAffineWhirSpec P))) (w : Unit) :
    (binaryAffineKnowledgeStateFunction P Ain cs h elems helems).extractAlong x tr w =
      some (binaryAffineExtract P Ain cs elems x tr w) := by
  rw [binaryAffineExtract_eq_whirExtract]
  exact whirKnowledgeStateFunction_extractAlong _ _ _ elems helems x tr w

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
        whirRbrError (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs) c ≤
      binaryAffineErrorSum P Ain cs :=
  (whirRbrError_sum_le _ _ path).trans (binaryAffineWhirErrorSum_le P Ain cs)

/-- **Round-by-round knowledge soundness of binary-field affine WHIR** ([ACFY24], Theorem 5.2,
with the affine folds of [CWYZ26]). In characteristic two, under the numerical hypotheses
`BinaryAffineSecure P Ain cs`, the verifier is round-by-round knowledge sound from
`whirInRel N.code k Ain` to `whirOutRel`, with the uniform sampler and the errors `whirRbrError`
of the bounds `binaryAffineBounds`. Along every path these errors sum to at most
`binaryAffineErrorSum` (`binaryAffineRbrError_sum_le`). -/
theorem binaryAffine_rbrKnowledgeSoundness (P : BinaryAffineParams F k N) (Ain : ℕ)
    (cs : BinaryAffineCerts P) (h : BinaryAffineSecure P Ain cs) :
    (oracleVerifier (binaryAffineWhir P)).rbrKnowledgeSoundnessOfNodes (whirInRel N.code k Ain)
      (fun _ _ => whirOutRel P.close.terminalMode)
      ⟨uniformDraw (whirSpec (binaryAffineWhirSpec P))⟩
      (whirRbrError (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)) :=
  whir_rbrKnowledgeSoundness _ _ (binaryAffineSecure_whirSecurity P h)

/-- **Knowledge soundness of binary-field affine WHIR with a measured extractor.** In
characteristic two, under `BinaryAffineSecure P Ain cs`, the verifier with uniform challenges is
classically knowledge sound from `whirInRel N.code k Ain` to every output relation that implies
`whirOutRel`, with the straight-line extractor `whirStraightLineExtractor` and the closed-form
error `binaryAffineErrorSum`. Every execution path of the extractor program costs at most
`whirExtractCostBound`. -/
theorem binaryAffine_classicalKnowledgeSoundnessWithResources (P : BinaryAffineParams F k N)
    (Ain : ℕ) (cs : BinaryAffineCerts P) (h : BinaryAffineSecure P Ain cs)
    {ProverOut WitOut : OracleTranscript (whirSpec (binaryAffineWhirSpec P)) → Type}
    {DecodedWit : Type}
    (outputRelation : Set (OracleVerifier.Output (LinearClaim F P.nf × (Fin (2 ^ P.nf) → F))
      (wordSlot F P.Nf.D.carrier P.kf).bundle × DecodedWit))
    (houtRel : ∀ z ∈ outputRelation, whirOutRel P.close.terminalMode z.1 ())
    (dec : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (LinearClaim F P.nf × (Fin (2 ^ P.nf) → F))
        (wordSlot F P.Nf.D.carrier P.kf).bundle) DecodedWit) :
    (oracleVerifier (binaryAffineWhir P)).classicalKnowledgeSoundnessWithResources
      (.ofStateless ⟨uniformDraw (whirSpec (binaryAffineWhirSpec P))⟩)
      {z | whirInRel N.code k Ain z.1 z.2} outputRelation dec
      (whirStraightLineExtractor (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
        (binaryAffineSecure_whirSecurity P h) Finset.univ.toList fun a => by simp)
      (binaryAffineErrorSum P Ain cs)
      (whirStraightLineProgram (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
        (binaryAffineSecure_whirSecurity P h) Finset.univ.toList fun a => by simp)
      (fun _ _ => whirExtractCostBound) :=
  have h' := whir_classicalKnowledgeSoundnessWithResources_le (binaryAffineWhirSpec P)
    (binaryAffineBounds P Ain cs) (binaryAffineSecure_whirSecurity P h) outputRelation houtRel dec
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
    (hε : ∀ c, whirRbrError (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs) c ≤ e)
    (hcount : ∀ path,
      (challengeNodesOn oracleRoles (whirSpec (binaryAffineWhirSpec P)) path).card ≤ m) :
    NARG.Verifier.knowledgeSoundness (oracleVerifier (binaryAffineWhir P)).toPlain.fiatShamir
      (world.prod (.cached _)) counts {z | whirInRel N.code k Ain z.1 z.2} outputRelation dec
      (fun q => (q + m : ℕ) * e) :=
  whir_fiatShamir_knowledgeSoundness (binaryAffineWhirSpec P) (binaryAffineBounds P Ain cs)
    (binaryAffineSecure_whirSecurity P h) houtRel world dec hcounts hε hcount

end Soundness

end Whir
