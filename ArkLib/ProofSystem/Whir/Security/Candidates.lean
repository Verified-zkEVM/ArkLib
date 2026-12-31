/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.Johnson.FiniteBounds
public import ArkLib.Data.CodingTheory.InterleavedCode.AgreementList
public import ArkLib.ProofSystem.Whir.ProductEncoding
public import ArkLib.ProofSystem.Whir.Stage.State

/-!
# The candidate list of a WHIR level

A level of WHIR holds a message `m : Fin (2 ^ (k + c)) → F` with `k` row bits. The verifier has a
word `f : ι → Fin (2 ^ k) → F` that a prover committed, and the security proof tracks the
*candidates* for `f`: the messages whose interleaved word agrees with `f` on at least `A`
positions. A position agrees when the whole column agrees. A WHIR level carries a candidate list
instead of one witness, so that a fold or a sample can shrink it, and the list stays small by the
Johnson bound.

The relations of this file say that a message is a candidate for a word and satisfies the pending
claims. The word is read through an accessor of the statement and the oracle data. A word that
the verifier reads from an oracle map and the virtual, partially folded word of a level are two
accessors of the same relation.

## Main definitions

* `Whir.candidates C k A f`: the messages whose interleaved word agrees with `f` on at least `A`
  positions.
* `Whir.CandidateRel C k A word claims`: a message is a candidate for the word of the input and
  satisfies every pending claim.
* `Whir.MultiCandidate C k A word claims x`: at the input `x`, two distinct messages satisfy
  `CandidateRel`. The sampling output requires the witness to satisfy both `CandidateRel` and
  `keep`, or two distinct messages to satisfy `CandidateRel`.
* `Whir.UniqueCandidateRel C k A word claims`: a message is a candidate that satisfies every
  pending claim, and every other such candidate equals it.
* `Whir.ListBoundCert n d A L`: a certificate, by the Johnson bound or by unique decoding, that
  every word has at most `L` candidates at the threshold `A` for the Reed–Solomon code of degree
  at most `d` on `n` points.

## Main statements

* `Whir.mem_candidates`: membership is an agreement count.
* `Whir.UniqueCandidateRel.candidateRel`: a unique candidate is a candidate.
* `Whir.EvaluableCode.interleavedWord_injective`: an injective encoder has an injective
  interleaved word.
* `Whir.image_candidates_eq_interleavedAgreementList`: the interleaved words of the candidates
  are the interleaved agreement list of the code, in the matrix layout of `Code`.
* `Whir.card_candidates_le_johnson`: the Johnson bound for the candidate list.
* `Whir.card_candidates_le_johnson_productEncoding`: the same for a product encoding on a domain
  of at least `2 ^ c` points.
* `Whir.ProductEncoding.card_candidates_le_johnson`: the same at the degree `2 ^ c - 1` of the
  product encoding, with no hypothesis on pairs of codewords.
* `Whir.ProductEncoding.card_candidates_le_one`: at most one candidate in the unique-decoding
  range `|ι| + (2 ^ c - 1) < 2 A`.
* `Whir.ListBoundCert.card_candidates_le`: a certificate bounds the candidate list of a product
  encoding. `Whir.ListBoundCert.le` and `Whir.ListBoundCert.lt` place its threshold between the
  degree and the domain size.
* `Whir.MultiCandidate.mono`: more claims mean fewer candidates, so `MultiCandidate` for more
  claims gives `MultiCandidate` for fewer.

## Implementation notes

* **Two layouts.** `Code.interleavedAgreementList` lists matrices `Matrix ι (Fin (2 ^ k)) F`,
  one codeword per row. `candidates` lists the messages of `2 ^ (k + c)` coefficients. The map
  `C.interleavedWord k` carries one to the other, and it is injective when `C.enc` is.
* **Computable list.** `candidates` filters the finite type of messages, so it is computable
  when the field and the domain are finite and equality in the field is decidable.
* **Differences from [ACFY24].** The candidate lists differ from the state function of Theorem 5.2
  in three ways. Agreement is counted per whole column on `ι` at every fold level, where Theorem
  5.2 lists codewords pointwise on `L ^ (2 ^ s)`. The thresholds are absolute counts of agreeing
  positions, and each fold round lowers them by `R.loss`. The stage theorems prove round-by-round
  knowledge soundness, which is stronger than the round-by-round soundness of Theorem 5.2.
* **Where `MultiCandidate` is discharged.** On an input with two candidates, the disjunct
  `MultiCandidate` makes a stage relation hold at every witness. A stage theorem alone therefore
  says nothing about such an input. The disjunct enters at `oodOutRel` (`Security/Sample.lean`). The
  level proof charges it to the collision event of the out-of-domain sample, or rules it out by a
  list bound of one, and the relation `wordRel` of a whole level has no such disjunct.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Whir

open Finset Interactive Interactive.Choreo
open ReedSolomon.HiddenDerivative (johnsonAgreement johnsonRhoMinus)

variable {F : Type} [Field F] {ι : Type} {c : ℕ}

/-- **The candidates for a word.** The messages `m` whose interleaved word `C.interleavedWord k m`
agrees with `f` on at least `A` positions. A position agrees when the whole column agrees. -/
def candidates [Fintype F] [Fintype ι] [DecidableEq F] (C : EvaluableCode F c ι) (k A : ℕ)
    (f : ι → Fin (2 ^ k) → F) : Finset (Fin (2 ^ (k + c)) → F) :=
  univ.filter fun m => A ≤ #(univ.filter fun x => C.interleavedWord k m x = f x)

/-- **Membership in the candidate list**: the interleaved word of `m` agrees with `f` on at least
`A` positions. -/
@[simp]
theorem mem_candidates [Fintype F] [Fintype ι] [DecidableEq F] (C : EvaluableCode F c ι)
    (k A : ℕ) (f : ι → Fin (2 ^ k) → F) (m : Fin (2 ^ (k + c)) → F) :
    m ∈ candidates C k A f ↔ A ≤ #(univ.filter fun x => C.interleavedWord k m x = f x) := by
  simp [candidates]

/-- **An injective encoder has an injective interleaved word.** Two messages with the same
interleaved word have the same rows, and a message is determined by its rows. -/
theorem EvaluableCode.interleavedWord_injective (C : EvaluableCode F c ι)
    (hinj : Function.Injective C.enc) (k : ℕ) : Function.Injective (C.interleavedWord k) := by
  intro m m' h
  rw [← ofRows_rows k m, ← ofRows_rows k m']
  congr 1
  funext u
  refine hinj (funext fun x => ?_)
  exact congrFun (congrFun h x) u

/-- **The two layouts of the candidate list.** The interleaved words of the candidates for `f`,
read as matrices with `Matrix.of`, are the interleaved codewords of the code `Set.range C.enc`
that agree with `f` on at least `A` positions (`Code.interleavedAgreementList`). A matrix of that
list has one row in the range of the encoder for each `u`, and the message is the table of those
rows (`ofRows`). -/
theorem image_candidates_eq_interleavedAgreementList [Fintype F] [Fintype ι] [DecidableEq F]
    (C : EvaluableCode F c ι) (k A : ℕ) (f : ι → Fin (2 ^ k) → F) :
    (candidates C k A f).image (fun m => Matrix.of (C.interleavedWord k m)) =
      Code.interleavedAgreementList (Set.range C.enc) A (Matrix.of f) := by
  ext U
  rw [Code.mem_interleavedAgreementList]
  simp only [Finset.mem_image, mem_candidates]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨fun u => ⟨rows k m u, rfl⟩, hm⟩
  · rintro ⟨hU, hA⟩
    choose r hr using hU
    have hrows : ∀ u, rows k (ofRows k r) u = r u := fun u => congrFun (rows_ofRows k r) u
    have hword : Matrix.of (C.interleavedWord k (ofRows k r)) = U := by
      funext x u
      simp only [Matrix.of_apply, EvaluableCode.interleavedWord, hrows]
      exact congrFun (hr u) x
    refine ⟨ofRows k r, ?_, hword⟩
    rw [← hword] at hA
    exact hA

/-- **The card of the candidate list is the card of the agreement list**, for an injective
encoder. -/
theorem card_candidates_eq [Fintype F] [Fintype ι] [DecidableEq F] (C : EvaluableCode F c ι)
    (hinj : Function.Injective C.enc) (k A : ℕ) (f : ι → Fin (2 ^ k) → F) :
    (candidates C k A f).card =
      (Code.interleavedAgreementList (Set.range C.enc) A (Matrix.of f)).card := by
  have hinj' : Function.Injective fun m => Matrix.of (C.interleavedWord k m) :=
    Matrix.of.injective.comp (C.interleavedWord_injective hinj k)
  rw [← image_candidates_eq_interleavedAgreementList, card_image_of_injective _ hinj']

/-- **Johnson bound for the candidate list.** Let `C.enc` be injective on the row messages, let
distinct codewords of the base code agree on at most `D ≤ r * |ι|` positions, and let
`(√r + η) * |ι| ≤ A` for `r, η > 0`. Then every word has at most `1 / (2 * η * √r)` candidates.
The proof is `Code.card_interleavedAgreementList_le_johnson` through
`card_candidates_eq`. -/
theorem card_candidates_le_johnson [Fintype F] [Fintype ι] [DecidableEq F]
    (C : EvaluableCode F c ι) (hinj : Function.Injective C.enc) (k A D : ℕ) {r η : ℝ}
    (hn : 0 < Fintype.card ι) (hr : 0 < r) (hη : 0 < η)
    (hD : (D : ℝ) ≤ r * Fintype.card ι)
    (hpair : ∀ u ∈ Set.range C.enc, ∀ v ∈ Set.range C.enc, u ≠ v → Code.agree u v ≤ D)
    (hA : (√r + η) * Fintype.card ι ≤ A) (f : ι → Fin (2 ^ k) → F) :
    ((candidates C k A f).card : ℝ) ≤ 1 / (2 * η * √r) := by
  rw [card_candidates_eq C hinj k A f]
  exact Code.card_interleavedAgreementList_le_johnson (κ := Fin (2 ^ k)) (Set.range C.enc) D A hn
    hr hη hD (fun U hU V hV hne => Code.agree_le_of_mem_interleavedCodeSet hpair hU hV hne) hA
    (Matrix.of f)

/-- **Johnson bound for the candidate list of a product encoding.** On a domain of at least
`2 ^ c` points the encoder of a product encoding is injective (`ProductEncoding.enc_injective`),
so `card_candidates_le_johnson` applies. -/
theorem card_candidates_le_johnson_productEncoding [Fintype F] [Fintype ι] [DecidableEq F]
    (E : ProductEncoding F c ι) (hcard : 2 ^ c ≤ Fintype.card ι) (k A D : ℕ) {r η : ℝ}
    (hr : 0 < r) (hη : 0 < η)
    (hD : (D : ℝ) ≤ r * Fintype.card ι)
    (hpair : ∀ u ∈ Set.range E.toEvaluableCode.enc, ∀ v ∈ Set.range E.toEvaluableCode.enc,
      u ≠ v → Code.agree u v ≤ D)
    (hA : (√r + η) * Fintype.card ι ≤ A) (f : ι → Fin (2 ^ k) → F) :
    ((candidates E.toEvaluableCode k A f).card : ℝ) ≤ 1 / (2 * η * √r) :=
  card_candidates_le_johnson E.toEvaluableCode (E.enc_injective hcard) k A D
    (Nat.two_pow_pos c |>.trans_le hcard) hr hη hD hpair hA f

/-- **Johnson bound for a product encoding at its degree.** Two distinct codewords of a product
encoding agree on at most `2 ^ c - 1` positions (`ProductEncoding.agree_le`), so
`card_candidates_le_johnson_productEncoding` applies with `D = 2 ^ c - 1`: for `r, η > 0` with
`2 ^ c - 1 ≤ r * |ι|` and `(√r + η) * |ι| ≤ A`, every word has at most `1 / (2 * η * √r)`
candidates. -/
theorem ProductEncoding.card_candidates_le_johnson [Fintype F] [Fintype ι] [DecidableEq F]
    (E : ProductEncoding F c ι) (hcard : 2 ^ c ≤ Fintype.card ι) (k A : ℕ) {r η : ℝ}
    (hr : 0 < r) (hη : 0 < η) (hD : ((2 ^ c - 1 : ℕ) : ℝ) ≤ r * Fintype.card ι)
    (hA : (√r + η) * Fintype.card ι ≤ A) (f : ι → Fin (2 ^ k) → F) :
    ((candidates E.toEvaluableCode k A f).card : ℝ) ≤ 1 / (2 * η * √r) :=
  card_candidates_le_johnson_productEncoding E hcard k A (2 ^ c - 1) hr hη hD
    (fun _ hu _ hv hne => E.agree_le hu hv hne) hA f

/-- **At most one candidate in the unique-decoding range.** If `|ι| + (2 ^ c - 1) < 2 * A`, two
candidates of a product encoding agree with the word, and hence with each other, on at least
`2 ^ c` common positions. These positions determine every row (`ProductEncoding.eq_of_enc_eqOn`),
so the two candidates are equal. -/
theorem ProductEncoding.card_candidates_le_one [Fintype F] [Fintype ι] [DecidableEq F]
    (E : ProductEncoding F c ι) {A : ℕ} (hA : Fintype.card ι + (2 ^ c - 1) < 2 * A) (k : ℕ)
    (f : ι → Fin (2 ^ k) → F) : (candidates E.toEvaluableCode k A f).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun m₁ h₁ m₂ h₂ => ?_
  let S (m : Fin (2 ^ (k + c)) → F) : Finset ι :=
    univ.filter fun x => E.toEvaluableCode.interleavedWord k m x = f x
  have h₁ : A ≤ (S m₁).card := (mem_candidates _ _ _ _ _).mp h₁
  have h₂ : A ≤ (S m₂).card := (mem_candidates _ _ _ _ _).mp h₂
  have hinter : 2 ^ c ≤ (S m₁ ∩ S m₂).card := by
    have hsum := card_union_add_card_inter (S m₁) (S m₂)
    have hunion := card_le_univ (S m₁ ∪ S m₂)
    omega
  rw [← ofRows_rows k m₁, ← ofRows_rows k m₂]
  congr 1
  funext u
  refine E.eq_of_enc_eqOn hinter fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := mem_inter.mp hx
  exact congrFun ((mem_filter.mp hx₁).2.trans (mem_filter.mp hx₂).2.symm) u

/-! ## The list-size certificate -/

/-- **A certificate that every word has at most `L` candidates** at the agreement threshold `A`,
for the Reed–Solomon code of degree at most `d` on `n` points. The Johnson case is stated with the
reduced rate `ρ₋ = d / n` (`ReedSolomon.HiddenDerivative.johnsonRhoMinus`), which is not the rate
`(d + 1) / n`. Both cases require `A ≤ n`. A larger threshold leaves every word with no
candidate, and a security statement under such a certificate would hold vacuously. -/
inductive ListBoundCert (n d A L : ℕ) : Prop where
  /-- **The Johnson case.** The degree `d` is positive and some `η > 0` puts the threshold `A` at
  least `(√ρ₋ + η) n` (`johnsonAgreement n d η * n`) and the list bound `L` at least
  `1 / (2 η √ρ₋)`. -/
  | johnson (hAn : A ≤ n) (hd : 0 < d) (η : ℝ) (hη : 0 < η)
      (hA : johnsonAgreement n d η * n ≤ A) (hL : 1 / (2 * η * √(johnsonRhoMinus n d)) ≤ L)
  /-- **The unique-decoding case.** Two codewords that each agree with a word on `A` of the `n`
  positions agree with each other on more than `d` positions when `n + d < 2 A`, so they are
  equal, and any `L ≥ 1` bounds the list. -/
  | unique (hAn : A ≤ n) (hA : n + d < 2 * A) (hL : 1 ≤ L)

namespace ListBoundCert

variable {n d A L : ℕ}

/-- **The threshold of a certificate is at most the domain size.** -/
theorem le (h : ListBoundCert n d A L) : A ≤ n := by
  rcases h with ⟨hAn, -⟩ | ⟨hAn, -⟩ <;> exact hAn

/-- **The threshold of a certificate exceeds the degree** on a nonempty domain. In the Johnson
case `A ≤ n` forces `ρ₋ < 1`, so `d / n = ρ₋ ≤ √ρ₋ < A / n`. -/
theorem lt (h : ListBoundCert n d A L) (hn : 0 < n) : d < A := by
  rcases h with ⟨hAn, -, η, hη, hA, -⟩ | ⟨hAn, hA, -⟩
  · simp only [johnsonAgreement] at hA
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    set x := johnsonRhoMinus n d
    have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hs := Real.sqrt_nonneg x
    have h1 : √x + η ≤ 1 :=
      (mul_le_iff_le_one_left hnR).mp (hA.trans (by exact_mod_cast hAn))
    have hxx : x ≤ √x :=
      calc x = √x * √x := (Real.mul_self_sqrt hx).symm
        _ ≤ √x * 1 := by gcongr; linarith
        _ = √x := mul_one _
    have hd : (d : ℝ) = x * n := (div_mul_cancel₀ _ hnR.ne').symm
    have hdA : (d : ℝ) < A :=
      calc (d : ℝ) = x * n := hd
        _ < (√x + η) * n := mul_lt_mul_of_pos_right (by linarith) hnR
        _ ≤ A := hA
    exact_mod_cast hdA
  · omega

/-- **The list bound of a certificate.** For a product encoding on a domain of at least `2 ^ c`
points, a certificate at the degree `2 ^ c - 1` bounds every candidate list at the threshold `A`
by `L`. The Johnson case is `ProductEncoding.card_candidates_le_johnson` at `r = ρ₋`, and the
unique-decoding case is `ProductEncoding.card_candidates_le_one`. -/
theorem card_candidates_le [Fintype F] [Fintype ι] [DecidableEq F] (E : ProductEncoding F c ι)
    (hcard : 2 ^ c ≤ Fintype.card ι) (h : ListBoundCert (Fintype.card ι) (2 ^ c - 1) A L)
    (k : ℕ) (f : ι → Fin (2 ^ k) → F) : (candidates E.toEvaluableCode k A f).card ≤ L := by
  rcases h with ⟨-, hd, η, hη, hA, hL⟩ | ⟨-, hA, hL⟩
  · have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Nat.two_pow_pos c |>.trans_le hcard
    have hr : 0 < johnsonRhoMinus (Fintype.card ι) (2 ^ c - 1) := by
      unfold johnsonRhoMinus
      exact div_pos (by exact_mod_cast hd) hnR
    have hD : ((2 ^ c - 1 : ℕ) : ℝ) ≤ johnsonRhoMinus (Fintype.card ι) (2 ^ c - 1) *
        Fintype.card ι := (div_mul_cancel₀ _ hnR.ne').ge
    exact Nat.cast_le (α := ℝ) |>.mp
      ((E.card_candidates_le_johnson hcard k A hr hη hD hA f).trans hL)
  · exact (E.card_candidates_le_one hA k f).trans hL

end ListBoundCert

/-! ## The candidate relations -/

section Relations

variable [Fintype F] [Fintype ι] [DecidableEq F] {S : Type} {B : OracleBundle}

/-- The set of pairs `(x, m)` where the message is a candidate for the input word with
threshold `A`, and every pending claim of the input holds on `m`. The word `word x` and the claims
`claims x` are read from the statement and the oracle data `x`, so the same relation serves a word
read through an oracle map and the virtual word of a level. -/
def CandidateRel (C : EvaluableCode F c ι) (k A : ℕ)
    (word : S × B.Data → ι → Fin (2 ^ k) → F)
    (claims : S × B.Data → List (LinearClaim F (k + c))) :
    Set ((S × B.Data) × (Fin (2 ^ (k + c)) → F)) :=
  {q | q.2 ∈ candidates C k A (word q.1) ∧ AllHold (claims q.1) q.2}

@[simp]
theorem mem_CandidateRel_iff (C : EvaluableCode F c ι) (k A : ℕ)
    (word : S × B.Data → ι → Fin (2 ^ k) → F)
    (claims : S × B.Data → List (LinearClaim F (k + c)))
    (x : S × B.Data) (m : Fin (2 ^ (k + c)) → F) :
    (x, m) ∈ CandidateRel C k A word claims ↔
      m ∈ candidates C k A (word x) ∧ AllHold (claims x) m :=
  Iff.rfl

/-- **Two candidates at one input.** At the input `x`, two distinct messages are candidates for the
word with threshold `A` that satisfy every pending claim (`CandidateRel`). Its negation says that
the input has at most one candidate. -/
def MultiCandidate (C : EvaluableCode F c ι) (k A : ℕ)
    (word : S × B.Data → ι → Fin (2 ^ k) → F)
    (claims : S × B.Data → List (LinearClaim F (k + c)))
    (x : S × B.Data) : Prop :=
  ∃ m₁ m₂, m₁ ≠ m₂ ∧ (x, m₁) ∈ CandidateRel C k A word claims ∧
    (x, m₂) ∈ CandidateRel C k A word claims

/-- The set of pairs `(x, m)` where `m` is the unique candidate at threshold `A` for
the word of `x` that satisfies every pending claim. -/
def UniqueCandidateRel (C : EvaluableCode F c ι) (k A : ℕ)
    (word : S × B.Data → ι → Fin (2 ^ k) → F)
    (claims : S × B.Data → List (LinearClaim F (k + c))) :
    Set ((S × B.Data) × (Fin (2 ^ (k + c)) → F)) :=
  {q | q ∈ CandidateRel C k A word claims ∧
    ∀ m', (q.1, m') ∈ CandidateRel C k A word claims → m' = q.2}

@[simp]
theorem mem_UniqueCandidateRel_iff (C : EvaluableCode F c ι) (k A : ℕ)
    (word : S × B.Data → ι → Fin (2 ^ k) → F)
    (claims : S × B.Data → List (LinearClaim F (k + c)))
    (x : S × B.Data) (m : Fin (2 ^ (k + c)) → F) :
    (x, m) ∈ UniqueCandidateRel C k A word claims ↔
      (x, m) ∈ CandidateRel C k A word claims ∧
        ∀ m', (x, m') ∈ CandidateRel C k A word claims → m' = m :=
  Iff.rfl

/-- A unique candidate is a candidate. -/
theorem UniqueCandidateRel.candidateRel {C : EvaluableCode F c ι} {k A : ℕ}
    {word : S × B.Data → ι → Fin (2 ^ k) → F}
    {claims : S × B.Data → List (LinearClaim F (k + c))} {x : S × B.Data}
    {m : Fin (2 ^ (k + c)) → F} (h : (x, m) ∈ UniqueCandidateRel C k A word claims) :
    (x, m) ∈ CandidateRel C k A word claims :=
  h.1

/-- **More claims mean fewer candidates.** Suppose every message that satisfies the claims
`claims' x` satisfies the claims `claims x`. If two candidates satisfy `claims' x`, they satisfy
`claims x`, so `MultiCandidate` for `claims'` gives `MultiCandidate` for `claims`. -/
theorem MultiCandidate.mono {C : EvaluableCode F c ι} {k A : ℕ}
    {word : S × B.Data → ι → Fin (2 ^ k) → F}
    {claims claims' : S × B.Data → List (LinearClaim F (k + c))} {x : S × B.Data}
    (h : ∀ m, AllHold (claims' x) m → AllHold (claims x) m)
    (hm : MultiCandidate C k A word claims' x) : MultiCandidate C k A word claims x := by
  obtain ⟨m₁, m₂, hne, h₁, h₂⟩ := hm
  exact ⟨m₁, m₂, hne, ⟨h₁.1, h m₁ h₁.2⟩, ⟨h₂.1, h m₂ h₂.2⟩⟩

end Relations

end Whir
