/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.ProofSystem.Whir.Security.Candidates
public import ArkLib.ProofSystem.Whir.Security.Read
public import ArkLib.ProofSystem.Whir.Stage.Sample

/-!
# Round-by-round knowledge of the WHIR batching stage

The batching stage `batchSeed B` draws the seed `ρ` of a batching schedule `B` and combines the
pending claims into one claim with the coefficients `B.coeffs ρ`. A message that satisfies the
combined claim satisfies every pending claim, unless the errors of the claims cancel at `ρ`. The
errors of a candidate `m'` are the vector `i ↦ (cl i).error m'`. For a candidate that fails a
pending claim, the vector is nonzero, and a zero-evading schedule
(`BatchSchedule.IsZeroEvading`) bounds the seeds at which a nonzero reachable vector cancels. A
candidate that satisfies every pending claim has the zero vector, which cancels at every seed and
is never bad. A candidate list of at most `L` messages gives the union bound
`L * B.evasionProbBound`.

Write `n = k' + c'` for the message bits of the next level. The new word has `k'` row bits, the
code `C' : EvaluableCode F c' ι'`, and threshold `A'`.

## Main definitions

* `Whir.batchInRel` requires a candidate that satisfies the pending claims.
* `Whir.batchOutRel`: the message is a candidate that satisfies the combined claim.
* `Whir.batchSeedWordCompat`: the word of the output statement is the word of the input.
* `Whir.combinedBad` means that the combination hides a candidate that fails a pending claim.
* `Whir.batchError` bounds the probability of this event for at most `L` candidates.
* `Whir.batchSeedBadEvents`, `Whir.batchSeedKnowledgeStateFunction`: the bad event and the named
  state function of `batchSeed`. `batchSeedOfList` and `batchSeedFor` have the same names with
  `OfList` and `For`.

## Main statements

* `Whir.readOutRel_eq_batchInRel`: the output relation of the read stage is the input relation of
  the batching stage.
* `Whir.allHold_or_combinedBad`: a candidate that satisfies the combined claim satisfies every
  pending claim, or a bad event holds.
* `Whir.batchSeed_knowledgeTerminal`: a valid output witness gives a valid input witness, or a bad
  event.
* `Whir.prob_batchSeedBad_le`: the bad event has probability at most `L * B.evasionProbBound`.
* `Whir.batchSeed_rbrKnowledgeSoundness`: round-by-round knowledge soundness of `batchSeed`, with
  the same statements for `batchSeedOfList` and `batchSeedFor`.

## Implementation notes

* **The extractor is the identity**, since the stage keeps the prover's message.
* **One stage, three statement maps.** The terminal proof uses the identity for `batchSeed`,
  zero padding for `batchSeedOfList` and `cls.get` for `batchSeedFor`. The input relation and
  bad event refer to the original pending claims. In list mode a bad seed must also pass the
  arity check, which ensures that the indexed family includes every pending claim.
* **Reachability.** The bound of a schedule holds only for the reachable error vectors. The
  theorems take the hypothesis `hreach` that the error vector of every candidate is reachable. It
  holds for the schedules `power`, `independent` and `eqTensor`, whose `Reachable` is `True`.
* **Computability.** `evasionError` is computable. Only the multiplication in `batchError` is
  noncomputable, since it needs `ENNReal.instCommSemiring`. No extractor evaluates either bound:
  the state functions are computable, and the bounds appear only in the theorems about them.
* **The new word is read from the statement and the oracle data.** The accessor
  `gword : S × O.Data → ι' → Fin (2 ^ k') → F` reads the new word at the input. The output
  statement is the combined claim, so `batchOutRel` takes a second accessor `gword'` on
  `LinearClaim F (k' + c') × O.Data`. The hypothesis `hgword` (`batchSeedWordCompat` and its
  variants) says that `gword'` at the output reads the word that `gword` reads at the input.
* **Read output is batch input.** `readOutRel` of `Security/Read.lean` is `batchInRel` with the
  pending claims `fun y => y.1.claims` (`readOutRel_eq_batchInRel`). The relations coincide on
  `ReadStmt R`. A composition must still pass the pending claims in the form its batching script
  expects.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp Finset
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι' : Type} [Fintype ι']
  {c' : ℕ} {O : OracleBundle}

/-! ## The relations of the batching stages -/

section Relations

variable {S : Type} (C' : EvaluableCode F c' ι') (k' A' : ℕ)
  (gword : S × O.Data → ι' → Fin (2 ^ k') → F)

/-- The candidate satisfies every pending claim. The accessor reads the claims from a vector,
a list with an arity check or a fixed list. -/
def batchInRel (pending : S × O.Data → List (LinearClaim F (k' + c'))) :
    S × O.Data → (Fin (2 ^ (k' + c')) → F) → Prop :=
  CandidateRel C' k' A' gword pending

/-- **The output relation of a batching stage.** The message is a candidate for the new word that
satisfies the combined claim, the statement of the output. It has no `MultiCandidate` disjunct. The
accessor `gword'` reads the new word at the output statement. -/
def batchOutRel (gword' : LinearClaim F (k' + c') × O.Data → ι' → Fin (2 ^ k') → F) :
    LinearClaim F (k' + c') × O.Data → (Fin (2 ^ (k' + c')) → F) → Prop :=
  CandidateRel C' k' A' gword' (fun y => [y.1])

/-- **The output relation of the read stage is the input relation of the batching stage.** With the
pending claims `fun y => y.1.claims` of the read statement, the two relations unfold to the same
candidate relation. -/
theorem readOutRel_eq_batchInRel {ι : Type} {k' : ℕ} (R : FoldingRound F ι (k' + c'))
    (C' : EvaluableCode F c' ι') (A' : ℕ) (gword : ReadStmt R × O.Data → ι' → Fin (2 ^ k') → F) :
    readOutRel R C' A' gword = batchInRel C' k' A' gword (fun y => y.1.claims) :=
  rfl

end Relations

/-! ## The bad event of a combination -/

section Combined

variable {n : ℕ}

/-- **The combination hides a candidate.** Some message of the list `cands` fails a pending claim
and satisfies the combined claim. -/
def combinedBad (cands : Finset (Fin (2 ^ n) → F)) (pending : List (LinearClaim F n))
    (cb : LinearClaim F n) : Prop :=
  ∃ m' ∈ cands, CombinedFails pending cb m'

omit [Fintype F] [DecidableEq F] in
/-- **A candidate that satisfies the combined claim satisfies every pending claim, or the
combination hides a candidate.** -/
theorem allHold_or_combinedBad {cands : Finset (Fin (2 ^ n) → F)} {pending : List (LinearClaim F n)}
    {cb : LinearClaim F n} {m : Fin (2 ^ n) → F} (hm : m ∈ cands) (hcb : cb.Holds m) :
    AllHold pending m ∨ combinedBad cands pending cb := by
  by_cases h : AllHold pending m
  · exact Or.inl h
  · exact Or.inr ⟨m, hm, h, hcb⟩

/-- **The error of `L` candidates.** The union bound over a list of at most `L` messages, each with
the error `evasionError B`. -/
noncomputable def batchError {C : Type} [Fintype C] {t : ℕ} (B : BatchSchedule F C t) (L : ℕ) :
    ℝ≥0∞ :=
  L * evasionError B

variable {C : Type} [Fintype C] [SampleableType C] {t : ℕ} {B : BatchSchedule F C t}

omit [Fintype F] in
/-- A union bound over the candidate list gives the batching error for at most `L` messages. -/
private theorem prob_combinedBad_le (hB : B.IsZeroEvading) {pending : List (LinearClaim F n)}
    {cls : Fin t → LinearClaim F n} (hcover : ∀ cl ∈ pending, ∃ i, cls i = cl)
    {cands : Finset (Fin (2 ^ n) → F)} {L : ℕ}
    (hreach : ∀ m ∈ cands, B.Reachable fun i => (cls i).error m) (hL : cands.card ≤ L) :
    Pr{let ρ ← $ᵗ C}[combinedBad cands pending (LinearClaim.combine (B.coeffs ρ) cls)] ≤
      batchError B L := by
  unfold combinedBad batchError
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) zero_le)
  exact prEvent_exists_finset_le_card_mul _ _ _ fun m hm =>
    prob_combinedFails_le hB hcover (hreach m hm)

end Combined

/-! ## Security of `batchSeed` after a statement map -/

section Mapped

variable {S C : Type} {t : ℕ} (B : BatchSchedule F C t) (C' : EvaluableCode F c' ι') (k' A' : ℕ)
  (pending : S → List (LinearClaim F (k' + c')))
  (family : S → Fin t → LinearClaim F (k' + c'))
  (gword : S × O.Data → ι' → Fin (2 ^ k') → F)
  (gword' : LinearClaim F (k' + c') × O.Data → ι' → Fin (2 ^ k') → F)

/-- A seed is bad if the combination of `family` hides a failure among the `pending` claims. -/
def mappedBatchSeedBadEvents (x : S × O.Data) : BadEventTree oracleRoles (batchSeedSpec C) :=
  .oracleChallenge
    (fun ρ => combinedBad (candidates C' k' A' (gword x)) (pending x.1)
      (LinearClaim.combine (B.coeffs ρ) (family x.1))) fun _ => .done

variable (hgword : ∀ s o ρ,
  gword' (LinearClaim.combine (B.coeffs ρ) (family s), o) = gword (s, o))

include hgword in
/-- Outside the bad event, a witness for the combined claim satisfies the original claims. -/
theorem mappedBatchSeed_knowledgeTerminal (x : S × O.Data)
    (tr : OracleTranscript (batchSeedSpec C)) (w : Fin (2 ^ (k' + c')) → F)
    (hout : batchOutRel C' k' A' gword'
      ((batchSeed (O := O) (W := Fin (2 ^ (k' + c')) → F) B (family x.1)).eval x.2 tr).2 w) :
    batchInRel C' k' A' gword (fun y => pending y.1) x w ∨
      (mappedBatchSeedBadEvents B C' k' A' pending family gword x).Occurs tr := by
  obtain ⟨ρ, ⟨⟩⟩ := tr
  rw [eval_batchSeed] at hout
  simp only [batchOutRel, CandidateRel, hgword x.1 x.2 ρ] at hout
  have hcb := hout.2 _ (List.mem_singleton_self _)
  rcases allHold_or_combinedBad (pending := pending x.1) hout.1 hcb with hall | hbad
  · exact Or.inl ⟨hout.1, hall⟩
  · exact Or.inr (Or.inl hbad)

/-- Run `batchSeed` on the indexed family and keep the original statement in the input relation.
The extractor returns the output witness unchanged. -/
def mappedBatchSeedKnowledgeStateFunction (hgword : ∀ s o ρ,
    gword' (LinearClaim.combine (B.coeffs ρ) (family s), o) = gword (s, o)) :
    (oracleVerifier (fun s => batchSeed (O := O) (W := Fin (2 ^ (k' + c')) → F) B
      (family s))).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F)
      (batchInRel C' k' A' gword (fun y => pending y.1))
      (fun _ _ => batchOutRel C' k' A' gword') :=
  badEventsKnowledgeStateFunction
    (fun s => batchSeed (O := O) (W := Fin (2 ^ (k' + c')) → F) B (family s))
    (batchInRel C' k' A' gword (fun y => pending y.1)) (batchOutRel C' k' A' gword')
    (mappedBatchSeedBadEvents B C' k' A' pending family gword) (fun _ _ w => w)
    fun x tr w _ => mappedBatchSeed_knowledgeTerminal B C' k' A' pending family gword gword'
      hgword x tr w

private theorem mappedBatchSeed_locallyBounded [Fintype C] [SampleableType C] {L : ℕ}
    (hprob : ∀ x : S × O.Data,
      Pr{let ρ ← $ᵗ C}[combinedBad (candidates C' k' A' (gword x)) (pending x.1)
        (LinearClaim.combine (B.coeffs ρ) (family x.1))] ≤ batchError B L) :
    KnowledgeStateFunction.LocallyBounded
      (mappedBatchSeedKnowledgeStateFunction B C' k' A' pending family gword gword' hgword)
      ⟨uniformDraw (batchSeedSpec C)⟩ (fun _ => batchError B L) := by
  unfold mappedBatchSeedKnowledgeStateFunction
  refine locallyBounded_badEventsKnowledgeStateFunction _ _ _ _ _ ?_ _
  exact fun x => ⟨hprob x, fun _ _ => trivial⟩

end Mapped

/-! ## The batching stage on `t` claims -/

section Seed

variable {C : Type} {t : ℕ} (B : BatchSchedule F C t) (C' : EvaluableCode F c' ι') (k' A' : ℕ)
  (gword : (Fin t → LinearClaim F (k' + c')) × O.Data → ι' → Fin (2 ^ k') → F)
  (gword' : LinearClaim F (k' + c') × O.Data → ι' → Fin (2 ^ k') → F)

/-- **The word of the output is the word of the input.** For every pending claims `cls`, oracle data
`o` and seed `ρ`, the accessor `gword'` at the output statement (the combined claim of `ρ`) reads
the word that `gword` reads at the input `(cls, o)`. -/
def batchSeedWordCompat : Prop :=
  ∀ (cls : Fin t → LinearClaim F (k' + c')) (o : O.Data) (ρ : C),
    gword' (LinearClaim.combine (B.coeffs ρ) cls, o) = gword (cls, o)

/-- **The bad events of `batchSeed`**, at the input `x`. The seed `ρ` is bad when some candidate for
the new word fails a pending claim and satisfies the combined claim of `ρ`. -/
def batchSeedBadEvents (x : (Fin t → LinearClaim F (k' + c')) × O.Data) :
    BadEventTree oracleRoles (batchSeedSpec C) :=
  mappedBatchSeedBadEvents B C' k' A' List.ofFn id gword x

/-- **The terminal condition of `batchSeed`.** If the output witness `w` is a candidate that
satisfies the combined claim, then `w` satisfies the input relation, or the seed of the transcript
is bad. Either `w` satisfies every pending claim, or it is a candidate that the combination hides.
-/
theorem batchSeed_knowledgeTerminal
    (hgword : batchSeedWordCompat B k' gword gword')
    (x : (Fin t → LinearClaim F (k' + c')) × O.Data)
    (tr : OracleTranscript (batchSeedSpec C)) (w : Fin (2 ^ (k' + c')) → F)
    (hout : batchOutRel C' k' A' gword'
      (((batchSeed (n := k' + c') (O := O) (W := Fin (2 ^ (k' + c')) → F) B x.1).eval x.2 tr).2.1,
        ((batchSeed (n := k' + c') (O := O) (W := Fin (2 ^ (k' + c')) → F) B x.1).eval x.2
          tr).2.2) w) :
    batchInRel C' k' A' gword (fun y => List.ofFn y.1) x w ∨
      (batchSeedBadEvents B C' k' A' gword x).Occurs tr :=
  mappedBatchSeed_knowledgeTerminal B C' k' A' List.ofFn id gword gword' hgword x tr w hout

/-- **The state function of `batchSeed`**, from `batchInRel` to `batchOutRel`: the bad-event state
function of `batchSeedBadEvents`, whose leaf is the identity. -/
def batchSeedKnowledgeStateFunction
    (hgword : batchSeedWordCompat B k' gword gword') :
    (oracleVerifier
      (batchSeed (n := k' + c') (O := O) (W := Fin (2 ^ (k' + c')) → F) B)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F)
      (batchInRel C' k' A' gword (fun y => List.ofFn y.1))
      (fun _ _ => batchOutRel C' k' A' gword') :=
  mappedBatchSeedKnowledgeStateFunction B C' k' A' List.ofFn id gword gword' hgword

/-- **The extractor of `batchSeed` is the identity**: along every transcript it returns the output
witness. -/
theorem batchSeedKnowledgeStateFunction_extractAlong
    (hgword : batchSeedWordCompat B k' gword gword')
    (x : (Fin t → LinearClaim F (k' + c')) × O.Data) (tr : OracleTranscript (batchSeedSpec C))
    (w : Fin (2 ^ (k' + c')) → F) :
    (batchSeedKnowledgeStateFunction B C' k' A' gword gword' hgword).extractAlong x tr w = some w :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

variable [Fintype C] [SampleableType C]

/-- **The bound at the seed of `batchSeed`.** Let the schedule `B` be zero-evading, let the error
vector `i ↦ (cls i).error m'` of every candidate be reachable, and let the candidate list have at
most `L` members. Then a uniform seed is bad with probability at most `L * B.evasionProbBound`. A
candidate that fails a pending claim has a nonzero error vector, and for each such candidate the
combined error vanishes at a seed with probability at most `B.evasionProbBound`. A candidate that
satisfies every pending claim has error zero at every seed and is never bad. The sum over the
candidates is the union bound. -/
theorem prob_batchSeedBad_le (hB : B.IsZeroEvading) {L : ℕ}
    (x : (Fin t → LinearClaim F (k' + c')) × O.Data)
    (hreach : ∀ m' ∈ candidates C' k' A' (gword x), B.Reachable fun i => (x.1 i).error m')
    (hL : (candidates C' k' A' (gword x)).card ≤ L) :
    Pr{let ρ ← $ᵗ C}[combinedBad (candidates C' k' A' (gword x)) (List.ofFn x.1)
      (LinearClaim.combine (B.coeffs ρ) x.1)] ≤ batchError B L := by
  exact prob_combinedBad_le hB (fun _ hc => List.mem_ofFn.mp hc) hreach hL

/-- **The state function of `batchSeed` is locally bounded**, with the uniform sampler and the error
`batchError B L` at the seed. -/
theorem batchSeedKnowledgeStateFunction_locallyBounded (hB : B.IsZeroEvading) {L : ℕ}
    (hgword : batchSeedWordCompat B k' gword gword')
    (hreach : ∀ x : (Fin t → LinearClaim F (k' + c')) × O.Data,
      ∀ m' ∈ candidates C' k' A' (gword x), B.Reachable fun i => (x.1 i).error m')
    (hL : ∀ x : (Fin t → LinearClaim F (k' + c')) × O.Data,
      (candidates C' k' A' (gword x)).card ≤ L) :
    KnowledgeStateFunction.LocallyBounded
      (batchSeedKnowledgeStateFunction B C' k' A' gword gword' hgword)
      ⟨uniformDraw (batchSeedSpec C)⟩ (fun _ => batchError B L) :=
  mappedBatchSeed_locallyBounded B C' k' A' List.ofFn id gword gword' hgword
    fun x => prob_batchSeedBad_le B C' k' A' gword hB x (hreach x) (hL x)

/-- **Round-by-round knowledge soundness of `batchSeed`**, from `batchInRel` to `batchOutRel`, with
the uniform sampler and the error `L * B.evasionProbBound` at the seed. The extractor is the
identity. -/
theorem batchSeed_rbrKnowledgeSoundness (hB : B.IsZeroEvading) {L : ℕ}
    (hgword : batchSeedWordCompat B k' gword gword')
    (hreach : ∀ x : (Fin t → LinearClaim F (k' + c')) × O.Data,
      ∀ m' ∈ candidates C' k' A' (gword x), B.Reachable fun i => (x.1 i).error m')
    (hL : ∀ x : (Fin t → LinearClaim F (k' + c')) × O.Data,
      (candidates C' k' A' (gword x)).card ≤ L) :
    (oracleVerifier
      (batchSeed (n := k' + c') (O := O) (W := Fin (2 ^ (k' + c')) → F)
        B)).rbrKnowledgeSoundness
      (batchInRel C' k' A' gword (fun y => List.ofFn y.1))
      (fun _ _ => batchOutRel C' k' A' gword')
      (fun _ => batchError B L) :=
  (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨batchSeedKnowledgeStateFunction B C' k' A' gword gword' hgword,
      batchSeedKnowledgeStateFunction_locallyBounded B C' k' A' gword gword' hB hgword hreach hL⟩

end Seed

/-! ## The batching stage on a list of claims -/

section OfList

variable {C : Type} {t : ℕ} (B : BatchSchedule F C t) (C' : EvaluableCode F c' ι') (k' A' : ℕ)
  (gword : List (LinearClaim F (k' + c')) × O.Data → ι' → Fin (2 ^ k') → F)
  (gword' : LinearClaim F (k' + c') × O.Data → ι' → Fin (2 ^ k') → F)

/-- The output accessor reads the input word at the combination for every list and seed. -/
def batchSeedOfListWordCompat : Prop :=
  ∀ (cls : List (LinearClaim F (k' + c'))) (o : O.Data) (ρ : C),
    gword' (LinearClaim.combine (B.coeffs ρ) fun i => LinearClaim.nth cls i, o) =
      gword (cls, o)

/-- A seed is bad if the list fits and the combination hides a candidate's failed claim.
An oversized list fails the arity check at every seed. -/
def batchSeedOfListBadEvents (x : List (LinearClaim F (k' + c')) × O.Data) :
    BadEventTree oracleRoles (batchSeedSpec C) :=
  .oracleChallenge
    (fun ρ => x.1.length ≤ t ∧ combinedBad (candidates C' k' A' (gword x)) x.1
      (LinearClaim.combine (B.coeffs ρ) fun i => LinearClaim.nth x.1 i)) fun _ => .done

/-- On acceptance the arity check passes, so the terminal condition for the mapped family
gives the input relation on the original list or a bad seed. -/
theorem batchSeedOfList_knowledgeTerminal
    (hgword : batchSeedOfListWordCompat B k' gword gword')
    (x : List (LinearClaim F (k' + c')) × O.Data)
    (tr : OracleTranscript (batchSeedSpec C)) (w : Fin (2 ^ (k' + c')) → F)
    (hchk : ∀ chk ∈ ((batchSeedOfList (O := O) (W := Fin (2 ^ (k' + c')) → F) B x.1).eval
      x.2 tr).1, chk.holds = true)
    (hout : batchOutRel C' k' A' gword'
      (((batchSeedOfList (n := k' + c') (O := O) (W := Fin (2 ^ (k' + c')) → F) B x.1).eval x.2
          tr).2.1,
        ((batchSeedOfList (n := k' + c') (O := O) (W := Fin (2 ^ (k' + c')) → F) B x.1).eval x.2
          tr).2.2) w) :
    batchInRel C' k' A' gword (fun y => y.1) x w ∨
      (batchSeedOfListBadEvents B C' k' A' gword x).Occurs tr := by
  obtain ⟨ρ, ⟨⟩⟩ := tr
  have hlen : x.1.length ≤ t := of_decide_eq_true (hchk _ List.mem_cons_self)
  have h := mappedBatchSeed_knowledgeTerminal B C' k' A' id (fun cls i => LinearClaim.nth cls i)
    gword gword' hgword x ⟨ρ, ⟨⟩⟩ w hout
  exact h.imp_right fun hbad => Or.inl ⟨hlen, hbad.resolve_right id⟩

/-- **The state function of `batchSeedOfList`**, from `batchInRel` to `batchOutRel`, with the
identity leaf. -/
def batchSeedOfListKnowledgeStateFunction
    (hgword : batchSeedOfListWordCompat B k' gword gword') :
    (oracleVerifier
      (batchSeedOfList (n := k' + c') (O := O) (W := Fin (2 ^ (k' + c')) → F)
        B)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F)
      (batchInRel C' k' A' gword (fun y => y.1))
      (fun _ _ => batchOutRel C' k' A' gword') :=
  badEventsKnowledgeStateFunction
    (batchSeedOfList (O := O) (W := Fin (2 ^ (k' + c')) → F) B)
    (batchInRel C' k' A' gword (fun y => y.1)) (batchOutRel C' k' A' gword')
    (batchSeedOfListBadEvents B C' k' A' gword) (fun _ _ w => w)
    (batchSeedOfList_knowledgeTerminal B C' k' A' gword gword' hgword)

/-- **The extractor of `batchSeedOfList` is the identity.** -/
theorem batchSeedOfListKnowledgeStateFunction_extractAlong
    (hgword : batchSeedOfListWordCompat B k' gword gword')
    (x : List (LinearClaim F (k' + c')) × O.Data)
    (tr : OracleTranscript (batchSeedSpec C)) (w : Fin (2 ^ (k' + c')) → F) :
    (batchSeedOfListKnowledgeStateFunction B C' k' A' gword gword' hgword).extractAlong
      x tr w = some w :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

variable [Fintype C] [SampleableType C]

/-- If the list fits, every claim appears in the indexed family. Otherwise the bad event
is empty. In both cases the probability is at most `batchError B L`. -/
theorem prob_batchSeedOfListBad_le (hB : B.IsZeroEvading) {L : ℕ}
    (x : List (LinearClaim F (k' + c')) × O.Data)
    (hreach : ∀ m' ∈ candidates C' k' A' (gword x),
      B.Reachable fun i => (LinearClaim.nth x.1 i).error m')
    (hL : (candidates C' k' A' (gword x)).card ≤ L) :
    Pr{let ρ ← $ᵗ C}[x.1.length ≤ t ∧ combinedBad (candidates C' k' A' (gword x)) x.1
      (LinearClaim.combine (B.coeffs ρ) fun i => LinearClaim.nth x.1 i)] ≤
        batchError B L := by
  by_cases hlen : x.1.length ≤ t
  · simp only [hlen, true_and]
    exact prob_combinedBad_le hB (LinearClaim.exists_nth_eq_of_mem hlen) hreach hL
  · exact (prEvent_eq_zero_of_forall_not _ _ fun _ h => hlen h.1).trans_le bot_le

/-- **The state function of `batchSeedOfList` is locally bounded**, with the uniform sampler and the
error `batchError B L` at the seed. -/
theorem batchSeedOfListKnowledgeStateFunction_locallyBounded (hB : B.IsZeroEvading) {L : ℕ}
    (hgword : batchSeedOfListWordCompat B k' gword gword')
    (hreach : ∀ x : List (LinearClaim F (k' + c')) × O.Data,
      ∀ m' ∈ candidates C' k' A' (gword x),
        B.Reachable fun i => (LinearClaim.nth x.1 i).error m')
    (hL : ∀ x : List (LinearClaim F (k' + c')) × O.Data,
      (candidates C' k' A' (gword x)).card ≤ L) :
    KnowledgeStateFunction.LocallyBounded
      (batchSeedOfListKnowledgeStateFunction B C' k' A' gword gword' hgword)
      ⟨uniformDraw (batchSeedSpec C)⟩ (fun _ => batchError B L) :=
  locallyBounded_badEventsKnowledgeStateFunction
    (batchSeedOfList (O := O) (W := Fin (2 ^ (k' + c')) → F) B) _ _
    (batchSeedOfListBadEvents B C' k' A' gword) _
    (fun x => ⟨prob_batchSeedOfListBad_le B C' k' A' gword hB x (hreach x) (hL x),
      fun _ _ => trivial⟩)
    (batchSeedOfList_knowledgeTerminal B C' k' A' gword gword' hgword)

/-- **Round-by-round knowledge soundness of `batchSeedOfList`**, from `batchInRel` to
`batchOutRel`, with the uniform sampler and the error `L * B.evasionProbBound` at the seed. -/
theorem batchSeedOfList_rbrKnowledgeSoundness (hB : B.IsZeroEvading) {L : ℕ}
    (hgword : batchSeedOfListWordCompat B k' gword gword')
    (hreach : ∀ x : List (LinearClaim F (k' + c')) × O.Data,
      ∀ m' ∈ candidates C' k' A' (gword x),
        B.Reachable fun i => (LinearClaim.nth x.1 i).error m')
    (hL : ∀ x : List (LinearClaim F (k' + c')) × O.Data,
      (candidates C' k' A' (gword x)).card ≤ L) :
    (oracleVerifier
      (batchSeedOfList (n := k' + c') (O := O) (W := Fin (2 ^ (k' + c')) → F)
        B)).rbrKnowledgeSoundness
      (batchInRel C' k' A' gword (fun y => y.1))
      (fun _ _ => batchOutRel C' k' A' gword')
      (fun _ => batchError B L) :=
  (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨batchSeedOfListKnowledgeStateFunction B C' k' A' gword gword' hgword,
      batchSeedOfListKnowledgeStateFunction_locallyBounded B C' k' A' gword gword'
        hB hgword hreach hL⟩

end OfList

/-! ## The batching stage for a given list of claims -/

section For

variable {C : ℕ → Type} (B : ∀ t, BatchSchedule F (C t) t) (C' : EvaluableCode F c' ι')
  (k' A' : ℕ) (cls : List (LinearClaim F (k' + c'))) (gword : Unit × O.Data → ι' → Fin (2 ^ k') → F)
  (gword' : LinearClaim F (k' + c') × O.Data → ι' → Fin (2 ^ k') → F)

/-- **The word of the output is the word of the input.** For every oracle data `o` and seed `ρ` of
the schedule `B cls.length`, the accessor `gword'` at the output statement (the combined claim of
`cls`) reads the word that `gword` reads at the input `((), o)`. -/
def batchSeedForWordCompat : Prop :=
  ∀ (o : O.Data) (ρ : C cls.length),
    gword' (LinearClaim.combine ((B cls.length).coeffs ρ) cls.get, o) = gword ((), o)

/-- **The bad events of `batchSeedFor`**, at the input `x`. The seed `ρ` of the schedule
`B cls.length` is bad when some candidate fails a claim of `cls` and satisfies the combined claim
of `ρ`. -/
def batchSeedForBadEvents (x : Unit × O.Data) :
    BadEventTree oracleRoles (batchSeedSpec (C cls.length)) :=
  mappedBatchSeedBadEvents (B cls.length) C' k' A' (fun _ => cls) (fun _ => cls.get) gword x

/-- **The terminal condition of `batchSeedFor`.** The analogue of `batchSeed_knowledgeTerminal` for
the fixed list `cls`. -/
theorem batchSeedFor_knowledgeTerminal
    (hgword : batchSeedForWordCompat B k' cls gword gword')
    (x : Unit × O.Data)
    (tr : OracleTranscript (batchSeedSpec (C cls.length))) (w : Fin (2 ^ (k' + c')) → F)
    (hout : batchOutRel C' k' A' gword'
      (((batchSeedFor (n := k' + c') (O := O) (W := Fin (2 ^ (k' + c')) → F) B cls x.1).eval x.2
          tr).2.1,
        ((batchSeedFor (n := k' + c') (O := O) (W := Fin (2 ^ (k' + c')) → F) B cls x.1).eval x.2
          tr).2.2) w) :
    batchInRel C' k' A' gword (fun _ => cls) x w ∨
      (batchSeedForBadEvents B C' k' A' cls gword x).Occurs tr :=
  mappedBatchSeed_knowledgeTerminal (B cls.length) C' k' A' (fun _ => cls) (fun _ => cls.get)
    gword gword' (fun _ => hgword) x tr w hout

/-- **The state function of `batchSeedFor`**, from `batchInRel` to `batchOutRel`, with the identity
leaf. -/
def batchSeedForKnowledgeStateFunction
    (hgword : batchSeedForWordCompat B k' cls gword gword') :
    (oracleVerifier
      (batchSeedFor (n := k' + c') (O := O) (W := Fin (2 ^ (k' + c')) → F)
        B cls)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (k' + c')) → F)
      (batchInRel C' k' A' gword (fun _ => cls))
      (fun _ _ => batchOutRel C' k' A' gword') :=
  mappedBatchSeedKnowledgeStateFunction (B cls.length) C' k' A' (fun _ => cls) (fun _ => cls.get)
    gword gword' (fun _ => hgword)

/-- **The extractor of `batchSeedFor` is the identity.** -/
theorem batchSeedForKnowledgeStateFunction_extractAlong
    (hgword : batchSeedForWordCompat B k' cls gword gword')
    (x : Unit × O.Data)
    (tr : OracleTranscript (batchSeedSpec (C cls.length))) (w : Fin (2 ^ (k' + c')) → F) :
    (batchSeedForKnowledgeStateFunction B C' k' A' cls gword gword' hgword).extractAlong
      x tr w = some w :=
  Choreo.badEventsKnowledgeStateFunction_extractAlong _ _ _ _ _ _ x tr w

variable [Fintype (C cls.length)] [SampleableType (C cls.length)]

/-- **The bound at the seed of `batchSeedFor`.** The analogue of `prob_batchSeedBad_le` for the
schedule `B cls.length` and the error vector `i ↦ (cls.get i).error m'`. -/
theorem prob_batchSeedForBad_le (hB : (B cls.length).IsZeroEvading) {L : ℕ} (x : Unit × O.Data)
    (hreach : ∀ m' ∈ candidates C' k' A' (gword x),
      (B cls.length).Reachable fun i => (cls.get i).error m')
    (hL : (candidates C' k' A' (gword x)).card ≤ L) :
    Pr{let ρ ← $ᵗ (C cls.length)}[combinedBad (candidates C' k' A' (gword x)) cls
      (LinearClaim.combine ((B cls.length).coeffs ρ) cls.get)] ≤ batchError (B cls.length) L := by
  exact prob_combinedBad_le hB (fun _ hc => List.mem_iff_get.mp hc) hreach hL

/-- **The state function of `batchSeedFor` is locally bounded**, with the uniform sampler and the
error `batchError (B cls.length) L` at the seed. -/
theorem batchSeedForKnowledgeStateFunction_locallyBounded (hB : (B cls.length).IsZeroEvading)
    {L : ℕ}
    (hgword : batchSeedForWordCompat B k' cls gword gword')
    (hreach : ∀ x : Unit × O.Data,
      ∀ m' ∈ candidates C' k' A' (gword x), (B cls.length).Reachable fun i => (cls.get i).error m')
    (hL : ∀ x : Unit × O.Data, (candidates C' k' A' (gword x)).card ≤ L) :
    KnowledgeStateFunction.LocallyBounded
      (batchSeedForKnowledgeStateFunction B C' k' A' cls gword gword' hgword)
      ⟨uniformDraw (batchSeedSpec (C cls.length))⟩ (fun _ => batchError (B cls.length) L) :=
  mappedBatchSeed_locallyBounded (B cls.length) C' k' A' (fun _ => cls) (fun _ => cls.get)
    gword gword' (fun _ => hgword)
    fun x => prob_batchSeedForBad_le B C' k' A' cls gword hB x (hreach x) (hL x)

/-- **Round-by-round knowledge soundness of `batchSeedFor`**, from `batchInRel` to `batchOutRel`,
with the uniform sampler and the error `L * (B cls.length).evasionProbBound` at the seed. -/
theorem batchSeedFor_rbrKnowledgeSoundness (hB : (B cls.length).IsZeroEvading) {L : ℕ}
    (hgword : batchSeedForWordCompat B k' cls gword gword')
    (hreach : ∀ x : Unit × O.Data,
      ∀ m' ∈ candidates C' k' A' (gword x), (B cls.length).Reachable fun i => (cls.get i).error m')
    (hL : ∀ x : Unit × O.Data, (candidates C' k' A' (gword x)).card ≤ L) :
    (oracleVerifier
      (batchSeedFor (n := k' + c') (O := O) (W := Fin (2 ^ (k' + c')) → F)
        B cls)).rbrKnowledgeSoundness
      (batchInRel C' k' A' gword (fun _ => cls))
      (fun _ _ => batchOutRel C' k' A' gword')
      (fun _ => batchError (B cls.length) L) :=
  (OracleVerifier.rbrKnowledgeSoundnessUsing_iff_exists_locallyBounded ..).mpr
    ⟨batchSeedForKnowledgeStateFunction B C' k' A' cls gword gword' hgword,
      batchSeedForKnowledgeStateFunction_locallyBounded B C' k' A' cls gword gword'
        hB hgword hreach hL⟩

end For

end Whir
