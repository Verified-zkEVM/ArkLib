/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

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
* `Whir.messageList elems n`: the messages `Fin n → F` over a list of field elements, in a fixed
  order. A search for the first candidate with a property walks through it.
* `Whir.CandidateRel C k A word claims`: a message is a candidate for the word of the input and
  satisfies every pending claim.
* `Whir.MultiCandidate C k A word claims x`: at the input `x`, two distinct messages satisfy
  `CandidateRel`. The sampling output requires the witness to satisfy both `CandidateRel` and
  `keep`, or two distinct messages to satisfy `CandidateRel`.
* `Whir.UniqueCandidateRel C k A word claims`: a message is a candidate that satisfies every
  pending claim, and every other such candidate equals it.

## Main statements

* `Whir.mem_candidates`: membership is an agreement count.
* `Whir.UniqueCandidateRel.candidateRel`: a unique candidate is a candidate.
* `Whir.mem_messageList`: a complete list of field elements gives a complete list of messages.
* `Whir.EvaluableCode.interleavedWord_injective`: an injective encoder has an injective
  interleaved word.
* `Whir.image_candidates_eq_interleavedAgreementList`: the interleaved words of the candidates
  are the interleaved agreement list of the code, in the matrix layout of `Code`.
* `Whir.card_candidates_le_johnson`: the Johnson bound for the candidate list.
* `Whir.card_candidates_le_johnson_productEncoding`: the same for a product encoding on a domain
  of at least `2 ^ c` points.
* `Whir.MultiCandidate.mono`: more claims mean fewer candidates, so `MultiCandidate` for more
  claims gives `MultiCandidate` for fewer.

## Implementation notes

* **Two layouts.** `Code.interleavedAgreementList` lists matrices `Matrix ι (Fin (2 ^ k)) F`,
  one codeword per row. `candidates` lists the messages of `2 ^ (k + c)` coefficients. The map
  `C.interleavedWord k` carries one to the other, and it is injective when `C.enc` is.
* **Computable list.** `candidates` filters the finite type of messages, so it is computable
  when the field and the domain are finite and equality in the field is decidable.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Whir

open Finset Interactive Interactive.Choreo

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

omit [Field F] in
/-- **The messages over a list of field elements.** Given a list `elems` of field elements, the
list of all functions `Fin n → F` with values in `elems`, in lexicographic order of the entries.
If `elems` lists every element of the field, so does `messageList elems n` for the functions
(`mem_messageList`). This is an ordered enumeration of the messages that a computable search can
walk through. -/
def messageList (elems : List F) : (n : ℕ) → List (Fin n → F)
  | 0 => [Fin.elim0]
  | n + 1 => elems.flatMap fun a => (messageList elems n).map (Fin.cons a)

omit [Field F] in
/-- **A complete list of field elements gives a complete list of messages.** If every field
element is in `elems`, then every message `m : Fin n → F` is in `messageList elems n`. -/
theorem mem_messageList {elems : List F} (helems : ∀ a, a ∈ elems) {n : ℕ} (m : Fin n → F) :
    m ∈ messageList elems n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => i.elim0)
  | succ n ih =>
    simp only [messageList, List.mem_flatMap, List.mem_map]
    exact ⟨m 0, helems _, Fin.tail m, ih _, Fin.cons_self_tail m⟩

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
    (hn : 0 < Fintype.card ι) (hr : 0 < r) (hη : 0 < η)
    (hD : (D : ℝ) ≤ r * Fintype.card ι)
    (hpair : ∀ u ∈ Set.range E.toEvaluableCode.enc, ∀ v ∈ Set.range E.toEvaluableCode.enc,
      u ≠ v → Code.agree u v ≤ D)
    (hA : (√r + η) * Fintype.card ι ≤ A) (f : ι → Fin (2 ^ k) → F) :
    ((candidates E.toEvaluableCode k A f).card : ℝ) ≤ 1 / (2 * η * √r) :=
  card_candidates_le_johnson E.toEvaluableCode (E.enc_injective hcard) k A D hn hr hη hD hpair
    hA f

/-! ## The candidate relations -/

section Relations

variable [Fintype F] [Fintype ι] [DecidableEq F] {S : Type} {B : OracleBundle}

/-- **The candidate relation.** The message `m` is a candidate for the word of the input, with
threshold `A`, and every pending claim of the input holds on `m`. The word `word x` and the claims
`claims x` are read from the statement and the oracle data `x`, so the same relation serves a word
read through an oracle map and the virtual word of a level. -/
def CandidateRel (C : EvaluableCode F c ι) (k A : ℕ)
    (word : S × B.Data → ι → Fin (2 ^ k) → F)
    (claims : S × B.Data → List (LinearClaim F (k + c))) :
    S × B.Data → (Fin (2 ^ (k + c)) → F) → Prop :=
  fun x m => m ∈ candidates C k A (word x) ∧ AllHold (claims x) m

/-- **Two candidates at one input.** At the input `x`, two distinct messages are candidates for the
word with threshold `A` that satisfy every pending claim (`CandidateRel`). Its negation says that
the input has at most one candidate. -/
def MultiCandidate (C : EvaluableCode F c ι) (k A : ℕ)
    (word : S × B.Data → ι → Fin (2 ^ k) → F)
    (claims : S × B.Data → List (LinearClaim F (k + c)))
    (x : S × B.Data) : Prop :=
  ∃ m₁ m₂, m₁ ≠ m₂ ∧ CandidateRel C k A word claims x m₁ ∧ CandidateRel C k A word claims x m₂

/-- **The unique candidate.** The message `m` is a candidate for the word of the input `x` with
threshold `A` that satisfies every pending claim, and every other message with these properties
equals `m`. -/
def UniqueCandidateRel (C : EvaluableCode F c ι) (k A : ℕ)
    (word : S × B.Data → ι → Fin (2 ^ k) → F)
    (claims : S × B.Data → List (LinearClaim F (k + c))) :
    S × B.Data → (Fin (2 ^ (k + c)) → F) → Prop :=
  fun x m => CandidateRel C k A word claims x m ∧ ∀ m', CandidateRel C k A word claims x m' → m' = m

/-- A unique candidate is a candidate. -/
theorem UniqueCandidateRel.candidateRel {C : EvaluableCode F c ι} {k A : ℕ}
    {word : S × B.Data → ι → Fin (2 ^ k) → F}
    {claims : S × B.Data → List (LinearClaim F (k + c))} {x : S × B.Data}
    {m : Fin (2 ^ (k + c)) → F} (h : UniqueCandidateRel C k A word claims x m) :
    CandidateRel C k A word claims x m :=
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
