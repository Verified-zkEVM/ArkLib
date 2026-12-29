/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol
public import ArkLib.ProofSystem.Whir.Instances.BinaryAffine.MulX

/-!
# Binary-field affine WHIR: the protocol

This module instantiates the generic WHIR protocol (`ArkLib.ProofSystem.Whir.Protocol`) with the
affine folding rounds of [CWYZ26] over the novel polynomial basis of [LCH14]. It is a generic
binary-affine instance and models no deployed system. The root module
`ArkLib.ProofSystem.Whir.Instances.BinaryAffine` names the closest deployed system and lists how
this instance differs from it.

Every word is committed under a novel-basis Reed–Solomon code: the product encoding
`ProductEncoding.novelBasis dom c β hβ` on a domain `dom`, for a basis `β` whose first `c`
elements are independent (`Whir.NovelDomain`). Each level has its own domain, basis and message
width, so the rate, the folded query domain and the domain of the next commitment can change from
level to level. The folding rounds multiply by `X` with `MulX.novelBasis`.

A level folds with the affine round (`FoldingRound.affine`) or with the equal-degree
affine round (`FoldingRound.equalDegreeAffine`), chosen by `Whir.AffineMode`. Both raise the
degree of a row by one per round, so `k` rounds take rows below `D` to rows below `D + k`, and the
message width must leave room for them.

Each level draws its out-of-domain samples in its `OodMode`, with the sample of its
`Whir.OodSampleKind`. The default univariate sample evaluates the message polynomial, written in
the novel basis, at a uniform field element (`NovelDomain.ood`). Two distinct messages of `2 ^ c`
coefficients agree at no more than `2 ^ c - 1` of the `q` field elements. Each sample therefore
costs `(2 ^ c - 1) / q` per pair of candidates. The multilinear sample (`OutOfDomainSample.eq`)
evaluates the multilinear extension of the message at a uniform point of `Fin c → F`. Two distinct
messages agree at no more than `c q ^ (c - 1)` of the `q ^ c` points. Each sample therefore costs
`c / q` per pair of candidates.

The positions are independent, with or without repeats (`Whir.SamplerMode`), read in the order of
the challenge. The batching schedule is the power schedule (`BatchSchedule.power`) at a fixed
arity. The closing stage uses the committed width, with no overflow coefficients or Sum-check
tail. It folds with the same rounds, checks the read claims directly or batched, and ends in the
direct or the deferred terminal mode.

## Main definitions

* `Whir.NovelDomain`: a domain with a novel basis, and its encoding `NovelDomain.encoding` and code
  `NovelDomain.code`.
* `Whir.AffineMode`, `Whir.AffineMode.round`: the choice of affine folding round.
* `Whir.SamplerMode`, `Whir.SamplerMode.sampler`, `Whir.SamplerMode.order`: the position sampler
  and its order.
* `Whir.OodSampleKind`, `Whir.OodSampleKind.Chal`, `Whir.OodSampleKind.sample`: the univariate or
  multilinear out-of-domain sample of a level, with its challenge count
  `Whir.OodSampleKind.chalCount` and collision count `Whir.OodSampleKind.maxCollisions`.
* `Whir.BinaryAffineLevelConfig`, `Whir.binaryAffineLevelSpec`: the configuration and the
  parameters of one level.
* `Whir.BinaryAffineCheckMode` selects a direct check or a power schedule of a given arity.
* `Whir.BinaryAffineCloseConfig`, `Whir.binaryAffineCloseSpec`: the closing stage.
* `Whir.BinaryAffineLevels.sampleable` gives the draws for each configured level.
* `Whir.BinaryAffineLevels`, `Whir.BinaryAffineLevels.toLevels`: the telescope of levels.
* `Whir.BinaryAffineParams`, `Whir.binaryAffineWhirSpec`, `Whir.binaryAffineWhir`: the protocol.
* `Whir.BinaryAffineLevels.Complete`, `Whir.BinaryAffineComplete`: numerical hypotheses of perfect
  completeness.

## Main statements

* `Whir.AffineMode.round_complete`, `Whir.AffineMode.round_securityProperties`: the folding rounds
  over the novel basis satisfy the round laws, from `MulX.novelBasis_spec`.
* `Whir.OodSampleKind.sample_collisionBound`: the sample of each kind satisfies its collision
  bound.
* `Whir.binaryAffineComplete_whirComplete`: the numerical hypotheses give `WhirComplete`.
* `Whir.binaryAffine_perfectlyComplete`: perfect completeness of binary-field affine WHIR.

## Implementation notes

* **Characteristic two.** The protocol objects are defined over any finite field. The statements
  that use the product rule of the novel basis (`MulX.novelBasis_spec`) assume `CharP F 2`.
* **The domain is not tied to the basis.** `NovelDomain` asks only that `dom` is injective and
  that the first `c` elements of `β` are independent. It does not relate `dom` to `β`. The domain
  of the additive NTT, built from the same basis, is one choice, but this file does not model it,
  and its results hold for any domain.
* **Headroom.** The honest relation `honestRel C k D` bounds the support of every row by `D`. A
  level of `k` rounds needs `D + k ≤ 2 ^ (k' + c')`, and the folded message, read with `k'` row
  bits, has rows below `D'` when `D + k ≤ 2 ^ k' * D'` (`BinaryAffineLevels.Complete`). Every
  level is an ordinary level (`Levels.cons`): no level sends the high part of the folded rows, as
  a split level (`Levels.overflow`) would. So for `k > 0` a witness whose rows have the full
  degree `2 ^ (k' + c') - 1` is outside the completeness hypotheses, and the verifier can reject
  the honest prover on it.
* **The modes and the systems they serve.** The configuration of a level and of the closing stage
  picks one option of each mode type. The options serve these systems and papers.
  - `AffineMode`: `affine` is the affine combiner of [CWYZ26] and the fold of the earlier affine
    leanVM (`c2212e53be`). `equalDegree` is the equal-degree affine combiner of [CWYZ26]. No
    deployed system is pinned for it. D22 decision 2 lists both affine folds.
  - `SamplerMode`: `iid` draws positions with repeats, as the ACFY24 instance of this library,
    the earlier affine leanVM (`sampleQueries`) and Plonky3's `p3-whir` at `2aa7885e`
    (`get_challenge_stir_queries`) do. `dedup` reads each drawn position once, as the option
    `deduplicate_in_domain` of the reference crate `worldfnd/whir` does (it is off by default).
    That crate sorts the positions, while this instance keeps the order of `List.dedup`.
  - `OodSampleKind`: `univariate` is the sample of this instance. `multilinear` is the sample of
    the earlier affine leanVM, which draws one point `z` and reads `eq(z, ·)`.
  - `OodMode`: `none` serves Ligerito, which has no out-of-domain samples (unique decoding,
    D22 §2). `block s` draws `s` points and then receives the answers, as the ACFY24 instance
    does, and as the earlier affine leanVM does with one point. `seq s` alternates points and
    answers. D22 §2 lists this order from its survey without naming a system, and no system is
    pinned for it here.
  - `ReplyMode`: `none` serves the ACFY24 instance and the earlier affine leanVM. `announce`
    sends the expected symbols before the batching, as Ligerito does (D22 §2).
  - `BinaryAffineBatchMode`: `exact` batches a fixed number of claims with the powers of one
    seed, as the ACFY24 instance and the earlier affine leanVM do with positions drawn with
    repeats. `ofList` pads a list of varying length to the arity, which deduplicated positions
    need.
  - `BinaryAffineCheckMode`: `direct` checks every final query, as the ACFY24 instance and
    the earlier affine leanVM do. `batched` checks one random combination of them. D22 §2 lists
    it from its survey without naming a system, and no system is pinned for it here.
  - `TerminalMode` (closing stage): `direct` evaluates the final weight, as the ACFY24 instance
    does.
    `deferred` returns the weight to the caller (D22 decision 3). D22 §2 lists it without naming
    a system, and no system is pinned for it here.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
* [Lin, S.-J., Chung, W.-H., and Han, Y. S., *Novel polynomial basis and its application to
    Reed–Solomon erasure codes*][LCH14]
* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor AdditiveNTT.Coset

/-! ## Novel-basis domains -/

/-- **A domain with a novel basis** for messages of `2 ^ c` coefficients: a finite domain with a
uniform sampler, its embedding into the field, and a basis `β` whose first `c` elements are
independent. -/
structure NovelDomain (F : Type) [Field F] (c : ℕ) : Type 1 where
  /-- The positions. -/
  D : FinDomain
  /-- The uniform sampler of the positions. -/
  [sampleable : SampleableType D.carrier]
  /-- The field value of each position. -/
  dom : D.carrier ↪ F
  /-- The basis of the novel polynomial basis. -/
  β : ℕ → F
  /-- The first `c` elements of the basis are independent. -/
  hβ : Independent β c

attribute [instance] NovelDomain.sampleable

namespace NovelDomain

variable {F : Type} [Field F] {c : ℕ}

/-- **The novel-basis encoding** of a domain: `ProductEncoding.novelBasis`. -/
abbrev encoding (N : NovelDomain F c) : ProductEncoding F c N.D.carrier :=
  ProductEncoding.novelBasis N.dom c N.β N.hβ

/-- **The novel-basis code** of a domain: the evaluable code of its encoding, the Reed–Solomon
code of degree below `2 ^ c` (at most `2 ^ c - 1`) on the domain. -/
abbrev code (N : NovelDomain F c) : EvaluableCode F c N.D.carrier :=
  N.encoding.toEvaluableCode

/-- **The novel-basis out-of-domain sample** of a domain: the value of the message polynomial at
a uniform field element. -/
abbrev ood (N : NovelDomain F c) : OutOfDomainSample F c F Unit :=
  OutOfDomainSample.novelBasis N.dom c N.β N.hβ

/-- **The shift of the domain**: multiplication by `X` in its novel basis. -/
abbrev mulX (N : NovelDomain F c) : MulX F c :=
  MulX.novelBasis c N.β

end NovelDomain

/-! ## The modes -/

/-- **The affine folding round of a level.** -/
inductive AffineMode : Type
  /-- The affine round `FoldingRound.affine`: no pre-challenge. It is the affine combiner of
  [CWYZ26] and the fold of the earlier affine leanVM (`c2212e53be`). -/
  | affine
  /-- The equal-degree affine round `FoldingRound.equalDegreeAffine`: a pre-challenge `θ`. It is
  the equal-degree affine combiner of [CWYZ26]; no deployed system is pinned for it. -/
  | equalDegree
  deriving DecidableEq

/-- **How the positions are drawn**: independent uniform positions, with or without repeats. -/
inductive SamplerMode : Type
  /-- `PositionSampler.iid`: repeats are read again, as in the ACFY24 instance, the earlier affine
  leanVM and Plonky3's `p3-whir`. -/
  | iid
  /-- `PositionSampler.dedup`: repeats are read once, as with the option `deduplicate_in_domain`
  of the reference crate `worldfnd/whir`. -/
  | dedup
  deriving DecidableEq

section Modes

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- **The folding round of a mode**, on rows of `c` message bits with the shift `X`. -/
def AffineMode.round (mode : AffineMode) (ι : Type) [Fintype ι] (c : ℕ) (X : MulX F c) :
    FoldingRound F ι c :=
  match mode with
  | .affine => FoldingRound.affine F ι c X
  | .equalDegree => FoldingRound.equalDegreeAffine F ι c X

/-- Both rounds raise the degree of a row by one. -/
@[simp]
theorem AffineMode.round_growth (mode : AffineMode) (ι : Type) [Fintype ι] (c : ℕ)
    (X : MulX F c) : (mode.round F ι c X).growth = 1 := by
  cases mode <;> rfl

/-- Both rounds lose one agreement position per round. -/
@[simp]
theorem AffineMode.round_loss (mode : AffineMode) (ι : Type) [Fintype ι] (c : ℕ)
    (X : MulX F c) : (mode.round F ι c X).loss = 1 := by
  cases mode <;> rfl

/-- Both rounds update the claim with a polynomial of degree two in the challenge. -/
@[simp]
theorem AffineMode.round_claimDegree (mode : AffineMode) (ι : Type) [Fintype ι] (c : ℕ)
    (X : MulX F c) : (mode.round F ι c X).claimDegree = 2 := by
  cases mode <;> rfl

/-- The pre-challenges of every mode are sampleable if the field is. -/
@[instance_reducible]
def AffineMode.sampleablePreChal [SampleableType F] (mode : AffineMode) (ι : Type) [Fintype ι]
    (c : ℕ) (X : MulX F c) : SampleableType (mode.round F ι c X).PreChal :=
  match mode with
  | .affine => inferInstanceAs (SampleableType PUnit.{1})
  | .equalDegree => inferInstanceAs (SampleableType F)

/-- The challenges of every mode are sampleable if the field is. -/
@[instance_reducible]
def AffineMode.sampleableChal [SampleableType F] (mode : AffineMode) (ι : Type) [Fintype ι]
    (c : ℕ) (X : MulX F c) : SampleableType (mode.round F ι c X).Chal :=
  match mode with
  | .affine => inferInstanceAs (SampleableType (F × F))
  | .equalDegree => inferInstanceAs (SampleableType (F × F))

/-- **The position sampler of a mode**: `s` independent positions on `ι`, with or without
repeats. -/
def SamplerMode.sampler (mode : SamplerMode) (ι : Type) [Fintype ι] [DecidableEq ι] (s : ℕ) :
    PositionSampler ι (Fin s → ι) :=
  match mode with
  | .iid => PositionSampler.iid ι s
  | .dedup => PositionSampler.dedup ι s

/-- **The order of the positions**: the entries of the challenge in order for `iid`. For `dedup`
the order is `List.dedup`, which keeps the *last* occurrence of each entry (`[1, 2, 1]` becomes
`[2, 1]`). The order decides which power of the batching seed each claim gets. -/
def SamplerMode.order (mode : SamplerMode) (ι : Type) [Fintype ι] [DecidableEq ι] (s : ℕ) :
    PositionOrder (mode.sampler ι s) :=
  match mode with
  | .iid => ⟨fun ch => List.ofFn ch, fun _ => rfl⟩
  | .dedup => ⟨fun ch => (List.ofFn ch).dedup, fun _ => Multiset.coe_dedup _⟩

end Modes

/-! ## The out-of-domain sample -/

/-- **The out-of-domain sample of a level**: univariate in the novel basis, or multilinear. -/
inductive OodSampleKind : Type
  /-- The univariate sample `NovelDomain.ood`: the message polynomial, written in the novel basis,
  at a uniform field element. -/
  | univariate
  /-- The multilinear sample `OutOfDomainSample.eq`: the multilinear extension of the message at a
  uniform point, as in the earlier affine leanVM. -/
  | multilinear
  deriving DecidableEq

namespace OodSampleKind

/-- **The challenge of a sample kind** for messages of `2 ^ c` coefficients over `F`: a field
element for the univariate sample and a point of `Fin c → F` for the multilinear sample. -/
def Chal (F : Type) (kind : OodSampleKind) (c : ℕ) : Type :=
  match kind with
  | .univariate => F
  | .multilinear => Fin c → F

/-- The challenges of every kind form a finite type if the field is finite. -/
instance instFintypeChal (F : Type) [Fintype F] (kind : OodSampleKind) (c : ℕ) :
    Fintype (kind.Chal F c) :=
  match kind with
  | .univariate => inferInstanceAs (Fintype F)
  | .multilinear => inferInstanceAs (Fintype (Fin c → F))

/-- The challenges of every kind are sampleable if the field is. -/
instance instSampleableTypeChal (F : Type) [SampleableType F] (kind : OodSampleKind) (c : ℕ) :
    SampleableType (kind.Chal F c) :=
  match kind with
  | .univariate => inferInstanceAs (SampleableType F)
  | .multilinear => inferInstanceAs (SampleableType (Fin c → F))

/-- **The number of challenges of a kind** over a field of `q` elements: `q` for the univariate
sample and `q ^ c` for the multilinear sample. -/
def chalCount (kind : OodSampleKind) (q c : ℕ) : ℕ :=
  match kind with
  | .univariate => q
  | .multilinear => q ^ c

/-- **The collision count of a kind** over a field of `q` elements: two distinct messages of
`2 ^ c` coefficients agree at no more than `2 ^ c - 1` univariate challenges, and at no more than
`c q ^ (c - 1)` multilinear challenges. -/
def maxCollisions (kind : OodSampleKind) (q c : ℕ) : ℕ :=
  match kind with
  | .univariate => 2 ^ c - 1
  | .multilinear => c * q ^ (c - 1)

/-- The challenge count of a kind is the number of its challenges. -/
@[simp]
theorem card_chal {F : Type} [Fintype F] (kind : OodSampleKind) (c : ℕ) :
    Fintype.card (kind.Chal F c) = kind.chalCount (Fintype.card F) c := by
  cases kind
  · rfl
  · change Fintype.card (Fin c → F) = Fintype.card F ^ c
    simp

variable {F : Type} [Field F] [Fintype F]

/-- **The out-of-domain sample of a kind** on the domain `N`: the novel-basis sample `N.ood`, or
the multilinear sample `OutOfDomainSample.eq F c`. -/
def sample {c : ℕ} (kind : OodSampleKind) (N : NovelDomain F c) :
    OutOfDomainSample F c (kind.Chal F c) Unit :=
  match kind with
  | .univariate => N.ood
  | .multilinear => OutOfDomainSample.eq F c

/-- The pair bound of the sample of a kind is the collision count of the kind. -/
@[simp]
theorem maxCollisions_sample {c : ℕ} (kind : OodSampleKind) (N : NovelDomain F c) :
    (kind.sample N).maxCollisions = kind.maxCollisions (Fintype.card F) c := by
  cases kind <;> rfl

/-- **The sample of every kind satisfies its collision bound**: the novel-basis bound
`OutOfDomainSample.novelBasis_collisionBound` or the multilinear bound
`OutOfDomainSample.eq_collisionBound`. -/
theorem sample_collisionBound [DecidableEq F] {c : ℕ} (kind : OodSampleKind)
    (N : NovelDomain F c) : (kind.sample N).CollisionBound := by
  cases kind
  · exact OutOfDomainSample.novelBasis_collisionBound _ _ _ _
  · exact OutOfDomainSample.eq_collisionBound _

end OodSampleKind

/-! ## The rounds over the novel basis -/

section Rounds

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {c : ℕ}

/-- **Completeness of the rounds over the novel basis.** In characteristic two, the folding round
of every mode with the shift of a novel-basis domain is complete for its encoding at every
round. -/
theorem AffineMode.round_complete [CharP F 2] (mode : AffineMode) (N : NovelDomain F c)
    (j : ℕ) : (mode.round F N.D.carrier c N.mulX).Complete N.encoding j := by
  cases mode
  · exact FoldingRound.affine_complete _ _ (MulX.novelBasis_spec N.dom c N.β N.hβ) j
  · exact FoldingRound.equalDegreeAffine_complete _ _ (MulX.novelBasis_spec N.dom c N.β N.hβ) j

/-- **The mutual correlated agreement error of a mode** at `2 ^ j` row pairs, degree `d` and
threshold `A`: the error of the interleaved affine combiner, or of the interleaved equal-degree
combiner, at loss one. -/
noncomputable def AffineMode.mcaError (mode : AffineMode) {ι : Type} [Fintype ι] (dom : ι ↪ F)
    (j d A : ℕ) : ENNReal :=
  match mode with
  | .affine => ReedSolomon.interleavedAffineMcaError dom (2 ^ j) d A 1
  | .equalDegree => ReedSolomon.interleavedEqualDegreeMcaError dom (2 ^ j) d A 1

/-- **The security properties of the rounds over the novel basis.** In characteristic two, the
folding round of every mode satisfies `FoldingRound.SecurityProperties` for the encoding of a
novel-basis domain, with the error `AffineMode.mcaError`. -/
theorem AffineMode.round_securityProperties [CharP F 2] (mode : AffineMode)
    (N : NovelDomain F c) :
    (mode.round F N.D.carrier c N.mulX).SecurityProperties N.encoding
      (fun j d A => mode.mcaError N.dom j d A) := by
  cases mode
  · exact FoldingRound.affine_securityProperties _ _ (MulX.novelBasis_spec N.dom c N.β N.hβ)
  · exact FoldingRound.equalDegreeAffine_securityProperties _ _
      (MulX.novelBasis_spec N.dom c N.β N.hβ)

end Rounds

/-! ## One level -/

/-- The two fixed-arity power schedules available in a binary affine level. -/
inductive BinaryAffineBatchMode
  /-- Pad the pending list to the configured arity. -/
  | ofList
  /-- Require exactly the configured number of claims. -/
  | exact
  deriving DecidableEq

/-- Use the field as the seed type for either fixed-arity schedule. -/
def BinaryAffineBatchMode.toBatchMode {F : Type} [Field F] (mode : BinaryAffineBatchMode)
    (arity : ℕ) : BatchMode F F :=
  match mode with
  | .ofList => .ofList (BatchSchedule.power F arity)
  | .exact => .exact (BatchSchedule.power F arity)

/-- **The configuration of a level**: the out-of-domain mode and sample, the number of positions
and how they are drawn, the reply mode, and the arity and mode of the batching. -/
structure BinaryAffineLevelConfig : Type where
  /-- The mode of the out-of-domain stage. -/
  oodMode : OodMode
  /-- The out-of-domain sample, univariate by default. -/
  oodKind : OodSampleKind := .univariate
  /-- The number of positions drawn. -/
  queries : ℕ
  /-- How the positions are drawn. -/
  sampler : SamplerMode
  /-- The mode of the reply stage. -/
  replyMode : ReplyMode
  /-- The arity of the power schedule. -/
  arity : ℕ
  /-- The mode of the batching stage. -/
  batchMode : BinaryAffineBatchMode
  deriving DecidableEq

section Level

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **One level of binary-field affine WHIR.** The old word has `k` row bits and the novel-basis
code of `N₀` on `k' + c'` bits. The level folds the `k` row bits with the round of `mode` and the
shift of `N₀`, commits the folded message under the novel-basis code of `N₁` with `k'` row bits,
draws the out-of-domain samples, reads the positions of the configuration and batches the claims
with the power schedule.

The out-of-domain sample is `cfg.oodKind.sample N₀`. By default it is univariate in the novel
basis (`NovelDomain.ood`): the message polynomial at a uniform field element, with the error
`(2 ^ (k' + c') - 1) / q` per sample and pair of candidates, where `q = |F|`. The multilinear
sample `OutOfDomainSample.eq` has the error `(k' + c') / q` instead. -/
def binaryAffineLevelSpec (mode : AffineMode) (k : ℕ) {k' c' : ℕ}
    (N₀ : NovelDomain F (k' + c')) (N₁ : NovelDomain F c') (cfg : BinaryAffineLevelConfig) :
    LevelSpec F k k' N₀.code N₁.code where
  R := mode.round F N₀.D.carrier (k' + c') N₀.mulX
  dom := N₀.dom
  OodChal := cfg.oodKind.Chal F (k' + c')
  OodIdx := Unit
  ood := cfg.oodKind.sample N₀
  oodIdx := [()]
  oodMode := cfg.oodMode
  PosChal := Fin cfg.queries → N₀.D.carrier
  sampler := cfg.sampler.sampler N₀.D.carrier cfg.queries
  order := cfg.sampler.order N₀.D.carrier cfg.queries
  replyMode := cfg.replyMode
  BatchChal := F
  batchMode := cfg.batchMode.toBatchMode cfg.arity

/-- **A level has uniform challenges** if the field is sampleable. -/
instance binaryAffineLevelSpec.hasUniformChallenges [SampleableType F] (mode : AffineMode)
    (k : ℕ) {k' c' : ℕ} (N₀ : NovelDomain F (k' + c')) (N₁ : NovelDomain F c')
    (cfg : BinaryAffineLevelConfig) :
    HasUniformChallenges (levelSpec (binaryAffineLevelSpec mode k N₀ N₁ cfg)) :=
  letI : SampleableType (binaryAffineLevelSpec mode k N₀ N₁ cfg).R.PreChal :=
    mode.sampleablePreChal F N₀.D.carrier (k' + c') N₀.mulX
  letI : SampleableType (binaryAffineLevelSpec mode k N₀ N₁ cfg).R.Chal :=
    mode.sampleableChal F N₀.D.carrier (k' + c') N₀.mulX
  letI : SampleableType (binaryAffineLevelSpec mode k N₀ N₁ cfg).OodChal :=
    inferInstanceAs (SampleableType (cfg.oodKind.Chal F (k' + c')))
  letI : SampleableType (binaryAffineLevelSpec mode k N₀ N₁ cfg).PosChal :=
    inferInstanceAs (SampleableType (Fin cfg.queries → N₀.D.carrier))
  letI : SampleableType (binaryAffineLevelSpec mode k N₀ N₁ cfg).BatchChal :=
    inferInstanceAs (SampleableType F)
  levelSpec.hasUniformChallenges _

end Level

/-! ## The closing stage -/

/-- The binary-affine verifier checks the read claims separately or batches them. -/
inductive BinaryAffineCheckMode
  /-- Check every claim on the sent message. -/
  | direct
  /-- Check a power combination of the claims, padded to the given arity. -/
  | batched (arity : ℕ)
  deriving DecidableEq

/-- **The configuration of the closing stage**: the number of positions and how they are drawn,
the check mode and the arity of its power schedule, and the terminal mode. -/
structure BinaryAffineCloseConfig : Type where
  /-- The number of positions drawn. -/
  queries : ℕ
  /-- How the positions are drawn. -/
  sampler : SamplerMode
  /-- How the read claims are checked. -/
  checkMode : BinaryAffineCheckMode
  /-- The terminal mode. -/
  terminalMode : TerminalMode
  deriving DecidableEq

section Close

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The closing stage of binary-field affine WHIR.** The last word has `k` row bits and the
novel-basis code of `N` on `n` bits. The stage folds the `k` row bits with the round of `mode`,
receives the folded message, reads the positions of the configuration, checks the read claims and
ends in the terminal mode of the configuration. -/
def binaryAffineCloseSpec (mode : AffineMode) (k : ℕ) {n : ℕ} (N : NovelDomain F n)
    (cfg : BinaryAffineCloseConfig) : CloseSpec F k N.code where
  work := N.code
  R := mode.round F N.D.carrier n N.mulX
  dom := N.dom
  PosChal := Fin cfg.queries → N.D.carrier
  sampler := cfg.sampler.sampler N.D.carrier cfg.queries
  order := cfg.sampler.order N.D.carrier cfg.queries
  checkMode := match cfg.checkMode with
    | .direct => .direct
    | .batched t => .batched (BatchSchedule.power F t)
  terminalMode := cfg.terminalMode

/-- **The closing stage has uniform challenges** if the field is sampleable. -/
instance binaryAffineCloseSpec.hasUniformChallenges [SampleableType F] (mode : AffineMode)
    (k : ℕ) {n : ℕ} (N : NovelDomain F n) (cfg : BinaryAffineCloseConfig) :
    HasUniformChallenges (closeSpec (binaryAffineCloseSpec mode k N cfg)) :=
  letI : SampleableType (binaryAffineCloseSpec mode k N cfg).R.PreChal :=
    mode.sampleablePreChal F N.D.carrier n N.mulX
  letI : SampleableType (binaryAffineCloseSpec mode k N cfg).R.Chal :=
    mode.sampleableChal F N.D.carrier n N.mulX
  letI : SampleableType (binaryAffineCloseSpec mode k N cfg).PosChal :=
    inferInstanceAs (SampleableType (Fin cfg.queries → N.D.carrier))
  letI : SampleableType (binaryAffineCloseSpec mode k N cfg).checkMode.Seed := by
    cases h : cfg.checkMode <;>
      simp only [binaryAffineCloseSpec, h, CheckMode.Seed] <;> infer_instance
  closeSpec.hasUniformChallenges _

end Close

/-! ## The telescope and the protocol -/

/-- **A telescope of binary-field affine levels.** `BinaryAffineLevels F k N kf Nf` runs from a
word with `k` row bits under the code of `N` to a word with `kf` row bits under the code of `Nf`.
Each level has its own mode, configuration and next domain. -/
inductive BinaryAffineLevels (F : Type) [Field F] :
    (k : ℕ) → {n : ℕ} → NovelDomain F n → (kf : ℕ) → {nf : ℕ} → NovelDomain F nf → Type 1
  /-- No level: the word stays. -/
  | nil {k n : ℕ} (N : NovelDomain F n) : BinaryAffineLevels F k N k N
  /-- A level from the domain `N₀` to the domain `N₁`, then the levels `rest` from `N₁`. -/
  | cons {k k' c' kf nf : ℕ} {N₀ : NovelDomain F (k' + c')} {N₁ : NovelDomain F c'}
      {Nf : NovelDomain F nf} (mode : AffineMode) (cfg : BinaryAffineLevelConfig)
      (rest : BinaryAffineLevels F k' N₁ kf Nf) : BinaryAffineLevels F k N₀ kf Nf

/-- **The parameters of binary-field affine WHIR** from a word with `k` row bits under the code of
`N`: the telescope of levels to the last domain `Nf`, and the mode and configuration of the
closing stage. -/
structure BinaryAffineParams (F : Type) [Field F] (k : ℕ) {n : ℕ} (N : NovelDomain F n) :
    Type 1 where
  /-- The row bits of the last word. -/
  kf : ℕ
  /-- The message bits of the code of the last word. -/
  nf : ℕ
  /-- The domain of the last word. -/
  Nf : NovelDomain F nf
  /-- The levels. -/
  levels : BinaryAffineLevels F k N kf Nf
  /-- The folding round of the closing stage. -/
  closeMode : AffineMode
  /-- The configuration of the closing stage. -/
  close : BinaryAffineCloseConfig

section Protocol

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The generic telescope of a binary-field affine telescope**: each level is
`binaryAffineLevelSpec`. -/
def BinaryAffineLevels.toLevels {k kf n nf : ℕ} {N : NovelDomain F n} {Nf : NovelDomain F nf} :
    BinaryAffineLevels F k N kf Nf → Levels F N.D k N.code Nf.D kf Nf.code
  | .nil N => .nil N.code
  | @BinaryAffineLevels.cons _ _ k _ _ _ _ N₀ N₁ _ mode cfg rest =>
    .cons (binaryAffineLevelSpec mode k N₀ N₁ cfg) rest.toLevels

variable {k n : ℕ} {N : NovelDomain F n}

/-- **The WHIR parameters of binary-field affine WHIR**: the generic telescope of the levels and
`binaryAffineCloseSpec` on the last domain. -/
abbrev binaryAffineWhirSpec (P : BinaryAffineParams F k N) : WhirSpec F N.D k N.code where
  Df := P.Nf.D
  kf := P.kf
  nf := P.nf
  Cf := P.Nf.code
  levels := P.levels.toLevels
  close := binaryAffineCloseSpec P.closeMode P.kf P.Nf P.close

/-- **Binary-field affine WHIR** uses the generic protocol
`whir` with the parameters `binaryAffineWhirSpec P`. The input is a claim on a message of
`k + n` bits with its word under the novel-basis code of `N`, and the output is the folded claim
and the final message. -/
def binaryAffineWhir (P : BinaryAffineParams F k N) :
    Choreo.OracleScript (LinearClaim F (k + n)) (wordSlot F N.D.carrier k).bundle
      (LinearClaim F P.nf × (Fin (2 ^ P.nf) → F)) (wordSlot F P.Nf.D.carrier P.kf).bundle
      (whirSpec (binaryAffineWhirSpec P)) (Fin (2 ^ (k + n)) → F) (Fin (2 ^ P.nf) → F) :=
  whir (binaryAffineWhirSpec P)

/-- The configuration at each level determines its local samplers. -/
instance BinaryAffineLevels.sampleable [SampleableType F] {k kf n nf : ℕ}
    {N : NovelDomain F n} {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → Levels.Sampleable Ls.toLevels.Samplers
  | .nil _ => ⟨PUnit.unit⟩
  | @BinaryAffineLevels.cons _ _ k _ _ _ _ N₀ N₁ _ mode cfg rest =>
    ⟨binaryAffineLevelSpec.hasUniformChallenges mode k N₀ N₁ cfg, rest.sampleable.draws⟩

end Protocol

/-! ## Perfect completeness -/

/-- **The arity of the power schedule fits the claims of a level.** The batching stage receives
the folded claim, one claim per out-of-domain sample and one claim per position read. In the mode
`ofList` they must be at most the arity. In the mode `exact` the positions must be drawn with
repeats, and the claims must be exactly the arity. -/
def BinaryAffineLevelConfig.ArityOk (cfg : BinaryAffineLevelConfig) : Prop :=
  match cfg.batchMode, cfg.sampler with
  | .ofList, _ => 1 + cfg.oodMode.samples + cfg.queries ≤ cfg.arity
  | .exact, .iid => 1 + cfg.oodMode.samples + cfg.queries = cfg.arity
  | .exact, .dedup => False

/-- Whether the arity fits is decidable. -/
instance (cfg : BinaryAffineLevelConfig) : Decidable cfg.ArityOk := by
  unfold BinaryAffineLevelConfig.ArityOk
  split <;> infer_instance

section Completeness

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The numerical hypotheses of perfect completeness of a telescope**, from rows below `Din` to
rows below `Dout`. At each level of `k` rounds from `k' + c'` message bits to `k'` row bits, the
rows leave room for the rounds (`Din + k ≤ 2 ^ (k' + c')`), the folded message has rows below the
next bound `D'` (`Din + k ≤ 2 ^ k' * D'`), and the arity fits. -/
def BinaryAffineLevels.Complete {k kf n nf : ℕ} {N : NovelDomain F n} {Nf : NovelDomain F nf} :
    BinaryAffineLevels F k N kf Nf → ℕ → ℕ → Prop
  | .nil _, Din, Dout => Dout = Din
  | @BinaryAffineLevels.cons _ _ k k' c' _ _ _ _ _ _ cfg rest, Din, Dout =>
    ∃ D', Din + k ≤ 2 ^ (k' + c') ∧ Din + k ≤ 2 ^ k' * D' ∧ cfg.ArityOk ∧ rest.Complete D' Dout

variable {k n : ℕ} {N : NovelDomain F n}

/-- **The numerical hypotheses of perfect completeness of binary-field affine WHIR**, for a first
message with rows below `Din`: the levels are complete to a bound `Dout`, the closing stage has
room for its `kf` rounds, and in the batched check the positions are at most the arity.

The levels need headroom: a level of `k` rounds on `k' + c'` message bits needs
`Din + k ≤ 2 ^ (k' + c')`, because no level sends the high part of the folded rows. For `k > 0`, a
witness with a row of the full degree `2 ^ (k' + c') - 1` is not covered, and the verifier can
reject the honest prover on it. -/
def BinaryAffineComplete (P : BinaryAffineParams F k N) (Din : ℕ) : Prop :=
  ∃ Dout, P.levels.Complete Din Dout ∧ Dout + P.kf ≤ 2 ^ P.nf ∧
    match P.close.checkMode with
    | .direct => True
    | .batched t => P.close.queries ≤ t

/-- Deduplicating positions can only shorten the list of queries. -/
private theorem SamplerMode.length_order_le (mode : SamplerMode) {ι : Type}
    [Fintype ι] [DecidableEq ι] {s : ℕ} (ch : Fin s → ι) :
    ((mode.order ι s).order ch).length ≤ s := by
  cases mode
  · exact (List.length_ofFn (f := ch)).le
  · exact (List.dedup_sublist (List.ofFn ch)).length_le.trans (List.length_ofFn.le)

/-- The numerical arity condition accounts for every claim sent to the batch stage. -/
private theorem BinaryAffineLevelConfig.arityFits (mode : AffineMode) (k : ℕ) {k' c' : ℕ}
    (N₀ : NovelDomain F (k' + c')) (N₁ : NovelDomain F c') (cfg : BinaryAffineLevelConfig)
    (h : cfg.ArityOk) : (binaryAffineLevelSpec mode k N₀ N₁ cfg).ArityFits := by
  intro ch
  change Fin cfg.queries → N₀.D.carrier at ch
  simp only [LevelSpec.claimCount, binaryAffineLevelSpec, List.length_singleton, mul_one]
  unfold ArityOk at h
  cases hb : cfg.batchMode with
  | ofList =>
    rw [hb] at h
    exact (Nat.add_le_add_left (cfg.sampler.length_order_le ch) _).trans h
  | exact =>
    cases hs : cfg.sampler
    · simpa [hb, hs, SamplerMode.order, BinaryAffineBatchMode.toBatchMode,
        BatchMode.Fits] using h
    · simp [hb, hs] at h

omit [Fintype F] [DecidableEq F] in
/-- If the table vanishes from index `2 ^ k * D'` on, each row vanishes from `D'` on. -/
private theorem rowsSupportLT_of_flat {k c D D' : ℕ} (h : D ≤ 2 ^ k * D')
    (m : Fin (2 ^ (k + c)) → F)
    (hm : RowsSupportLT 0 D (castMsg (Nat.zero_add _).symm m)) :
    RowsSupportLT k D' m := by
  intro u w hw
  let i : Fin (2 ^ (k + c)) := ⟨_, row_index_lt u w⟩
  have hi : D ≤ i.val :=
    h.trans ((Nat.mul_le_mul_left _ hw).trans (Nat.le_add_left _ _))
  simpa [rows, castMsg, i] using hm ⟨0, Nat.two_pow_pos 0⟩ i hi

/-- Each numerical level certificate supplies the generic headroom and row bounds. -/
private theorem BinaryAffineLevels.complete_toLevels [CharP F 2] {k kf n nf : ℕ}
    {N : NovelDomain F n} {Nf : NovelDomain F nf} :
    (Ls : BinaryAffineLevels F k N kf Nf) → (Din Dout : ℕ) → Ls.Complete Din Dout →
      Ls.toLevels.Complete Din Dout
  | .nil _, _, _, h => h
  | @BinaryAffineLevels.cons _ _ k k' c' _ _ N₀ N₁ _ mode cfg rest, _, _, h => by
    obtain ⟨D', hroom, hrows, harity, hrest⟩ := h
    refine ⟨D', ⟨⟨N₀.encoding, rfl, rfl, mode.round_complete N₀⟩, ?_, ?_,
      cfg.arityFits mode k N₀ N₁ harity⟩, rest.complete_toLevels _ _ hrest⟩
    · simpa [binaryAffineLevelSpec] using hroom
    · simp only [binaryAffineLevelSpec, AffineMode.round_growth, mul_one]
      exact rowsSupportLT_of_flat hrows

/-- **The numerical hypotheses give the hypotheses of generic completeness.** In characteristic
two, `BinaryAffineComplete P Din` gives `WhirComplete (binaryAffineWhirSpec P) Din`: the
encodings are the novel-basis encodings, the rounds are complete by `AffineMode.round_complete`,
and the headroom, row and arity conditions follow from the numerical ones. -/
theorem binaryAffineComplete_whirComplete [CharP F 2] (P : BinaryAffineParams F k N) {Din : ℕ}
    (h : BinaryAffineComplete P Din) : WhirComplete (binaryAffineWhirSpec P) Din := by
  obtain ⟨Dout, hlevels, hroom, harity⟩ := h
  refine ⟨Dout, P.levels.complete_toLevels _ _ hlevels,
    ⟨⟨P.Nf.encoding, rfl, rfl, P.closeMode.round_complete P.Nf⟩, ?_, ?_⟩⟩
  · simpa [binaryAffineWhirSpec, binaryAffineCloseSpec] using hroom
  · intro ch
    cases hb : P.close.checkMode with
    | direct => simp [binaryAffineWhirSpec, binaryAffineCloseSpec, hb, CheckMode.Fits]
    | batched t =>
      simp only [hb] at harity
      simp only [binaryAffineWhirSpec, binaryAffineCloseSpec, hb, CheckMode.Fits]
      exact (P.close.sampler.length_order_le ch).trans harity

/-- **Perfect completeness of binary-field affine WHIR.** In characteristic two, under the
numerical hypotheses `BinaryAffineComplete P Din`, an honest prover whose message satisfies the
claim, has rows below `Din` and is committed under the novel-basis code of `N` ends with the
folded claim satisfied by the message that it sent in the clear. -/
theorem binaryAffine_perfectlyComplete [CharP F 2] (P : BinaryAffineParams F k N) {Din : ℕ}
    (h : BinaryAffineComplete P Din) :
    Choreo.PerfectlyComplete (binaryAffineWhir P) (honestRel N.code k Din) closeHonestOut :=
  whir_perfectlyComplete (binaryAffineWhirSpec P) (binaryAffineComplete_whirComplete P h)

end Completeness

end Whir
