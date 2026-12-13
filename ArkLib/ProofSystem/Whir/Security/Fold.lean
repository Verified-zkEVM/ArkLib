/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Interactive.Choreo.KnowledgeBadEvents
public import ArkLib.ProofSystem.Whir.Security.Candidates
public import ArkLib.ProofSystem.Whir.Stage.Fold
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Round-by-round knowledge soundness of the WHIR folding rounds

The folding round `foldRoundOf` of a folding rule `R : FoldingRound F ι c` is round-by-round
knowledge sound from a candidate list at level `j + 1` to a candidate list at level `j`. The
statement of the round carries one linear claim. The input relation holds at a message `m` when
`m` is a candidate for the word of level `j + 1` and the claim holds on `m`. The output relation is
the same for the folded word at level `j` and the updated claim.

## Main definitions

* `Whir.foldRoundAt`: the round from `j + 1 + c` bits to `j + c` bits, the body of `foldLoop`.
* `Whir.foldRel`: the candidate relation of a statement with one claim.
* `Whir.FoldWordCompat`: the word of the output is the fold of the word of the input.
* `Whir.FoldingRound.McaBoundAt`: the mutual correlated agreement bound for one pre-challenge.
* `Whir.FoldingRound.RowLiftCompat`: the fold of the interleaved word of recovered rows is the
  interleaved word of the folded message.
* `Whir.foldChalBad`, `Whir.foldRoundBadEvents`: the bad event at the challenge of the round.
* `Whir.foldRoundExtract`: the extractor of the round, a message that folds to the output witness.
* `Whir.foldRoundKnowledgeStateFunction`: the bad-event state function of the round.
* `Whir.foldRoundError`, `Whir.foldLoopError`: the errors of a round and of the loop.

## Main statements

* `Whir.FoldingRound.RowLiftCompat.of_growth_zero`: a fold with no growth satisfies
  `RowLiftCompat`.
* `Whir.FoldingRound.McaBoundAt.of_subsingleton`: for a trivial pre-challenge, `McaBound` gives
  `McaBoundAt`.
* `Whir.foldRound_knowledgeTerminal`: a valid output witness gives a valid input witness, or a
  bad event.
* `Whir.prob_foldRoundBad_le`: the bad event at the challenge has probability at most
  `ε + L * claimDegree / |F|`.
* `Whir.foldRound_rbrKnowledgeSoundness`: round-by-round knowledge soundness of one round.
* `Whir.foldLoop_rbrKnowledgeSoundness`: round-by-round knowledge soundness of the loop.

## Implementation notes

* **The level of a round.** `foldRound R j` starts at `j + c + 1` bits, but the candidate relation
  at row level `j + 1` is on `(j + 1) + c` bits. The theorems use `foldRoundAt R j`, which is
  `foldRoundOf R j (Nat.add_right_comm j 1 c)` and is the body of `foldLoop`. Its input statement
  has `j + 1 + c` bits, so `foldRel E (j + 1)` applies to it with no cast.
* **The two thresholds.** The threshold `A` is the agreement of the output level, the one that
  `exceptional`, `McaBoundAt` and `NonExceptionalWitnessLift` use for the folded word. A lift of an
  output candidate to the input word loses at most `R.loss` agreements, so the input relation has
  the threshold `A - R.loss`. In the loop the thresholds satisfy `thr (j + 1) = thr j - R.loss`.
* **The pre-challenge.** The pre-challenge and the challenge are separate nodes, because the
  prover's message sits between them. The bound `McaBound` is for the pair. A round bound needs
  the bound for a fixed pre-challenge, so `McaBoundAt` fixes it. The two agree when
  `PreChal = Unit`, which holds for the scalar fold and for the deployed affine fold
  (`McaBoundAt.of_subsingleton`).
* **Degrees.** Take `hd : d + 1 = 2 ^ c`. A row of a message has `2 ^ c` coefficients, so it is a
  polynomial of degree at most `d`, and every message satisfies `RowsSupportLT k (d + 1)`
  (`rowsSupportLT_two_pow`). The lift of `NonExceptionalWitnessLift` gives rows with
  `RowDegreeBound d`, which is `degree < d` or `degree ≤ d`. Both are below `d + 1`, so the rows are
  those of a message of the code (`ProductEncoding.range_enc`).
* **The row lift.** The extractor folds the message of the recovered rows `Q`, and needs the fold
  of its interleaved word to be the interleaved word of its fold. `Complete.column` gives this only
  for a message with headroom (`RowsSupportLT (j + 1) D` and `D + growth ≤ 2 ^ c`). Recovered rows
  do not have it in general. `RowLiftCompat` states the identity for the recovered rows directly.
  It follows from `Complete` for a fold with no growth (`RowLiftCompat.of_growth_zero`). For the
  affine folds it holds in a degree-ordered basis, because `rowDegreeStrict` leaves the headroom
  that `MulX.Spec` needs. It is a hypothesis of the theorems, not a consequence of
  `SecurityProperties`.
* **The bad event.** At the pre-challenge there is none. At the challenge `ch`, given the pre
  challenge `pre` and the prover's message `msg`, the event holds when `(pre, ch)` is exceptional
  for the word, or when a candidate `m` of the input that fails the claim or whose message is not
  honest still passes the updated claim on its fold. The first is bounded by `McaBoundAt`. The
  second, for each of at most `L` candidates, by `ClaimSoundness`, with error
  `claimDegree / |F|`.
* **The extractor.** `foldRoundExtract` returns a candidate that folds to the output witness. It
  is a choice, and it is `0` when there is none. If the event does not occur, then
  `NonExceptionalWitnessLift` shows that such a candidate exists, and the choice satisfies the
  input relation (`foldRound_knowledgeTerminal`).
* **The read-back.** The equation `K.extractAlong x tr w = some (leaf x tr w)` for a bad-event
  state function is `Choreo.badEventsKnowledgeStateFunction_extractAlong`, which
  `foldRoundKnowledgeStateFunction_extractAlong` specializes to this round.
* **The loop.** `foldLoop_rbrKnowledgeSoundness` uses
  `Choreo.rbrKnowledgeSoundness_repeatDown_uniform` with `foldRel E j (thr j) (word j)` at
  boundary `j`. The tail casts the bit count `0 + c` to `c`.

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

/-! ## Message bits and degrees -/

section Degrees

variable {F : Type} [Field F] {c : ℕ}

/-- **Every message has rows below `2 ^ c`.** A row has `2 ^ c` entries, so its support is below
`2 ^ c`. With `d + 1 = 2 ^ c`, every message satisfies `RowsSupportLT k (d + 1)`. -/
theorem rowsSupportLT_two_pow (k : ℕ) (m : Fin (2 ^ (k + c)) → F) : RowsSupportLT k (2 ^ c) m :=
  fun _ w hw => absurd w.2 (Nat.not_lt.mpr hw)

end Degrees

/-! ## Bounds for one pre-challenge -/

namespace FoldingRound

variable {F : Type} [Field F] {ι : Type} {c : ℕ} (R : FoldingRound F ι c)

open Classical in
/-- **The mutual correlated agreement bound for one pre-challenge.** For every pre-challenge `pre`
and every received word `f`, the challenges `ch` with `(pre, ch)` exceptional are at most an `ε`
fraction of all challenges. The round uses it because the pre-challenge and the challenge are
separate nodes. -/
def McaBoundAt (dom : ι ↪ F) (j d A : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ (pre : R.PreChal) (f : Fin (2 ^ (j + 1)) → ι → F),
    ((univ.filter fun ch : R.Chal => R.exceptional dom d A f (pre, ch)).card : ℝ≥0∞) /
      Fintype.card R.Chal ≤ ε

/-- **`McaBound` gives `McaBoundAt` for a trivial pre-challenge.** If the pre-challenge space has
one element, as for the scalar fold and for the deployed affine fold, the pairs of challenges are
the challenges. -/
theorem McaBoundAt.of_subsingleton [Subsingleton R.PreChal] {dom : ι ↪ F} {j d A : ℕ}
    {ε : ℝ≥0∞} (h : R.McaBound dom j d A ε) : R.McaBoundAt dom j d A ε := by
  classical
  intro pre f
  refine le_trans ?_ (h f)
  have hcard : Fintype.card (R.PreChal × R.Chal) = Fintype.card R.Chal := by
    have : Unique R.PreChal := uniqueOfSubsingleton pre
    rw [Fintype.card_prod, Fintype.card_unique, one_mul]
  rw [hcard]
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast card_le_card_of_injOn (fun ch => (pre, ch))
    (fun ch hch => by simpa using hch) (fun a _ b _ hab => (Prod.mk.inj hab).2)

open Polynomial in
/-- **The fold of recovered rows is the fold of the code.** Let `m` be a message whose rows
`rows (j + 1) m` encode to the evaluations of polynomials `Q v` with `RowDegreeBound d`, as the lift
of `NonExceptionalWitnessLift` produces them. Then folding the columns of the interleaved word of
`m` by `(pre, ch)` gives the interleaved word of the folded message `R.foldMessage pre ch m`.

This is the statement of `Complete.column`, without the headroom hypothesis
`RowsSupportLT (j + 1) D m` with `D + growth ≤ 2 ^ c`. Recovered rows have no such room in
general, so the extractor cannot use `Complete.column`. The cases are:

* **The scalar fold.** It has `growth = 0`, so `Complete.column` at `D = 2 ^ c` applies to every
  message (`RowLiftCompat.of_growth_zero`).
* **The two affine folds.** The row multiplied by `X` has degree below `d = 2 ^ c - 1`, because
  `rowDegreeStrict` is set. In a degree-ordered basis (the monomial and the novel basis) this
  gives message support below `2 ^ c - 1`, which is the headroom that `MulX.Spec` needs.
* **A product encoding whose basis is not degree-ordered.** The headroom can fail, and so can this
  statement. The hypothesis is then a genuine assumption on the pair of the round and the
  encoding. -/
def RowLiftCompat (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (j d : ℕ) : Prop :=
  ∀ (pre : R.PreChal) (ch : R.Chal) (Q : Fin (2 ^ (j + 1)) → F[X])
    (m : Fin (2 ^ (j + c + 1)) → F),
    (∀ v, R.RowDegreeBound d v (Q v)) →
    (∀ v x, E.toEvaluableCode.enc (rows (j + 1) (castMessageBits j m) v) x =
      (Q v).eval (E.dom x)) →
    ∀ x, R.foldColumn pre ch (E.dom x)
        (E.toEvaluableCode.interleavedWord (j + 1) (castMessageBits j m) x) =
      E.toEvaluableCode.interleavedWord j (R.foldMessage pre ch m) x

/-- **A fold with no growth satisfies `RowLiftCompat`.** If `R.growth = 0`, then every message
meets the headroom hypothesis of `Complete.column` at `D = 2 ^ c`, since every message satisfies
`RowsSupportLT (j + 1) (2 ^ c)` (`rowsSupportLT_two_pow`). So `hC.column` gives the statement for
every message, and the polynomial rows are not needed. -/
theorem RowLiftCompat.of_growth_zero {R : FoldingRound F ι c} {E : ProductEncoding F c ι}
    {j d : ℕ} (hC : R.Complete E j) (hg : R.growth = 0) : R.RowLiftCompat E j d := by
  intro pre ch _ m _ _
  exact hC.column pre ch m (2 ^ c) (by simp [hg]) (rowsSupportLT_two_pow _ _)

end FoldingRound

/-! ## The relations of a round -/

section Relations

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}
  {B : OracleBundle} (R : FoldingRound F ι c) (E : ProductEncoding F c ι)

/-- **The folding round at row level `j`**, from `j + 1 + c` bits to `j + c` bits. It is
`foldRoundOf R j (Nat.add_right_comm j 1 c)`, the body of `foldLoop`. -/
abbrev foldRoundAt (j : ℕ) :
    Choreo.OracleScript (FoldStmt R (j + 1 + c)) B (FoldStmt R (j + c)) B (foldRoundSpec R)
      (Fin (2 ^ (j + 1 + c)) → F) (Fin (2 ^ (j + c)) → F) :=
  foldRoundOf R j (Nat.add_right_comm j 1 c)

/-- **The candidate relation of a statement with one claim.** The message is a candidate with
threshold `A` for the word `word x` at row level `k`, and the claim of the statement holds on it. -/
abbrev foldRel (k A : ℕ) (word : FoldStmt R (k + c) × B.Data → ι → Fin (2 ^ k) → F) :
    FoldStmt R (k + c) × B.Data → (Fin (2 ^ (k + c)) → F) → Prop :=
  CandidateRel E.toEvaluableCode k A word (fun x => [x.1.claim])

/-- **The word of the output is the fold of the word of the input.** The output word of the
statement after the round with challenges `(pre, ch)` and message `msg` is the fold of every column
of the input word by `(pre, ch)`, at the field value of the position. -/
def FoldWordCompat (j : ℕ) (word : FoldStmt R (j + 1 + c) × B.Data → ι → Fin (2 ^ (j + 1)) → F)
    (word' : FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F) : Prop :=
  ∀ (s : FoldStmt R (j + 1 + c)) (o : B.Data) (pre : R.PreChal) (msg : R.Msg) (ch : R.Chal)
    (x : ι),
    word' (⟨R.updateClaim pre ch msg (s.claim.cast (Nat.add_right_comm j 1 c)),
        s.history ++ [(pre, ch)]⟩, o) x = R.foldColumn pre ch (E.dom x) (word (s, o) x)

end Relations

/-! ## The bad events of a round -/

section BadEvents

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}
  {B : OracleBundle} (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (j d A : ℕ)
  (word : FoldStmt R (j + 1 + c) × B.Data → ι → Fin (2 ^ (j + 1)) → F)

/-- **The bad challenges of a round**, at the input `x`, for the pre-challenge `pre` and the
prover's message `msg`. The challenge `ch` is bad when `(pre, ch)` is exceptional for the word of
`x`, or when some candidate `m` of the input, with threshold `A - R.loss`, fails the claim or has a
message that is not the honest one, and the updated claim still holds on its fold. -/
def foldChalBad (x : FoldStmt R (j + 1 + c) × B.Data) (pre : R.PreChal) (msg : R.Msg)
    (ch : R.Chal) : Prop :=
  R.exceptional E.dom d A (fun v y => word x y v) (pre, ch) ∨
    ∃ m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) (word x),
      ¬ ((x.1.claim.cast (Nat.add_right_comm j 1 c)).Holds
            (castMsg (Nat.add_right_comm j 1 c) m) ∧
          msg = R.honestMsg pre (x.1.claim.cast (Nat.add_right_comm j 1 c)).weight
            (castMsg (Nat.add_right_comm j 1 c) m)) ∧
        (R.updateClaim pre ch msg (x.1.claim.cast (Nat.add_right_comm j 1 c))).Holds
          (R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m))

/-- **The bad events of a folding round.** There is none at the pre-challenge. At the challenge,
the event is `foldChalBad` for the pre-challenge and the message of the transcript. -/
def foldRoundBadEvents (x : FoldStmt R (j + 1 + c) × B.Data) :
    BadEventTree oracleRoles (foldRoundSpec R) :=
  .oracleChallenge (fun _ => False) fun pre =>
    .message fun msg =>
      .oracleChallenge (fun ch => foldChalBad R E j d A word x pre msg ch) fun _ => .done

/-- **The extractor of a folding round.** A message of level `j + 1` that is a candidate for the
word and folds to the output witness `w` under the challenges of the transcript. If there is none,
the extractor returns the zero message. -/
noncomputable def foldRoundExtract (x : FoldStmt R (j + 1 + c) × B.Data)
    (tr : OracleTranscript (foldRoundSpec R)) (w : Fin (2 ^ (j + c)) → F) :
    Fin (2 ^ (j + 1 + c)) → F :=
  let pre : R.PreChal := tr.1
  let ch : R.Chal := tr.2.2.1
  open Classical in
  if h : ∃ m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) (word x),
      R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m) = w then h.choose else 0

end BadEvents

/-! ## The terminal condition and the state function -/

section StateFunction

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}
  {B : OracleBundle} (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (j d A : ℕ)
  (word : FoldStmt R (j + 1 + c) × B.Data → ι → Fin (2 ^ (j + 1)) → F)
  (word' : FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F)

/-- Away from exceptional challenges, an output candidate lifts to an input candidate
whose fold is exactly the output message. -/
private theorem exists_fold_candidate (hd : d + 1 = 2 ^ c) (hcard : 2 ^ c ≤ Fintype.card ι)
    (hrow : R.RowLiftCompat E j d) (hN : R.NonExceptionalWitnessLift E.dom j d A)
    (f : ι → Fin (2 ^ (j + 1)) → F) (pre : R.PreChal) (ch : R.Chal)
    (hne : ¬ R.exceptional E.dom d A (fun v x => f x v) (pre, ch))
    (w : Fin (2 ^ (j + c)) → F)
    (hw : w ∈ candidates E.toEvaluableCode j A (fun x => R.foldColumn pre ch (E.dom x) (f x))) :
    ∃ m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) f,
      R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m) = w := by
  choose P hdeg heval using fun u =>
    ReedSolomon.mem_code_iff_eval.mp (E.interleavedWord_mem_code j w u)
  have hP (u) : (P u).degree ≤ d := by
    rw [← Polynomial.degree_lt_succ_iff, hd]
    exact hdeg u
  let S := univ.filter fun x => ∀ u,
    (P u).eval (E.dom x) = R.foldColumn pre ch (E.dom x) (f x) u
  have hS : A ≤ S.card := by
    refine ((mem_candidates _ _ _ _ _).mp hw).trans (card_le_card ?_)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, fun u =>
      (heval u x).trans (congrFun (mem_filter.mp hx).2 u)⟩
  obtain ⟨Q, hQ, hfold, hloss⟩ :=
    hN (fun v x => f x v) (pre, ch) P hne hP hS
  have hrange (v) : (fun x => (Q v).eval (E.dom x)) ∈ LinearMap.range E.toEvaluableCode.enc := by
    rw [E.range_enc, ← hd]
    exact ReedSolomon.evalOnPoints_mem_code_succ_of_degree_le (hQ v).degree_le
  choose r hr using fun v => LinearMap.mem_range.mp (hrange v)
  let m := ofRows (j + 1) r
  have hm (v x) : E.toEvaluableCode.enc (rows (j + 1) m v) x = (Q v).eval (E.dom x) := by
    rw [show rows (j + 1) m = r from rows_ofRows _ _]
    exact congrFun (hr v) x
  refine ⟨m, (mem_candidates _ _ _ _ _).mpr ?_, ?_⟩
  · let mismatch (x : ι) := ∃ v, (Q v).eval (E.dom x) ≠ f x v
    have hb : (S.filter mismatch).card ≤ R.loss := hloss
    have ht := card_filter_add_card_filter_not (s := S) mismatch
    have hgood : A - R.loss ≤ (S.filter fun x => ¬ mismatch x).card := by omega
    refine hgood.trans (card_le_card ?_)
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, funext fun v => (hm v x).trans ?_⟩
    exact by_contra fun h => (mem_filter.mp hx).2 ⟨v, h⟩
  · apply E.toEvaluableCode.interleavedWord_injective (E.enc_injective hcard) j
    funext x
    have hcol := hrow pre ch Q (castMsg (Nat.add_right_comm j 1 c) m) hQ hm x
    refine hcol.symm.trans ?_
    have he : E.toEvaluableCode.interleavedWord (j + 1) m x =
        fun v => (Q v).eval (E.dom x) := funext fun v => hm v x
    change R.foldColumn pre ch (E.dom x) (E.toEvaluableCode.interleavedWord (j + 1) m x) = _
    rw [he]
    exact funext fun u => (hfold x u).symm.trans (heval u x)

/-- **The terminal condition of a folding round.** Let the rows have degree `d` with
`d + 1 = 2 ^ c`, let the domain have at least `2 ^ c` points, let the round satisfy the
row-lift compatibility `RowLiftCompat` and the witness lift at `j`, and let `word'` be the fold of
`word`. If the
output witness `w` is a candidate for the folded word with the updated claim, then the extracted
message is a candidate for the input word with the input claim, or a bad event occurred on the
transcript. -/
theorem foldRound_knowledgeTerminal (hd : d + 1 = 2 ^ c) (hcard : 2 ^ c ≤ Fintype.card ι)
    (hrow : R.RowLiftCompat E j d) (hN : R.NonExceptionalWitnessLift E.dom j d A)
    (hword : FoldWordCompat R E j word word') (x : FoldStmt R (j + 1 + c) × B.Data)
    (tr : OracleTranscript (foldRoundSpec R)) (w : Fin (2 ^ (j + c)) → F)
    (hout : foldRel R E j A word'
      (((foldRoundAt (B := B) R j x.1).eval x.2 tr).2.1,
        ((foldRoundAt (B := B) R j x.1).eval x.2 tr).2.2) w) :
    foldRel R E (j + 1) (A - R.loss) word x (foldRoundExtract R E j A word x tr w) ∨
      (foldRoundBadEvents R E j d A word x).Occurs tr := by
  obtain ⟨pre, msg, ch, ⟨⟩⟩ := tr
  by_cases hbad : foldChalBad R E j d A word x pre msg ch
  · exact Or.inr (Or.inr (Or.inl hbad))
  left
  let cl := x.1.claim.cast (Nat.add_right_comm j 1 c)
  have hw : w ∈ candidates E.toEvaluableCode j A
      (fun y => R.foldColumn pre ch (E.dom y) (word x y)) := by
    rw [← funext (hword x.1 x.2 pre msg ch)]
    exact hout.1
  have hlift := exists_fold_candidate R E j d A hd hcard hrow hN (word x) pre ch
    (fun h => hbad (.inl h)) w hw
  have hpass : (R.updateClaim pre ch msg cl).Holds w :=
    hout.2 _ (List.mem_singleton_self _)
  unfold foldRoundExtract
  dsimp only
  rw [dite_eq_left hlift]
  obtain ⟨hmem, heq⟩ := hlift.choose_spec
  refine ⟨hmem, ?_⟩
  simp only [AllHold, List.mem_singleton, forall_eq]
  apply (LinearClaim.holds_cast (Nat.add_right_comm j 1 c) _ _).mp
  by_contra hfail
  exact hbad (.inr ⟨hlift.choose, hmem, fun h => hfail h.1, heq.symm ▸ hpass⟩)

/-- **The state function of a folding round**, from `foldRel E (j + 1) (A - R.loss) word` to
`foldRel E j A word'`: the bad-event state function of `foldRoundBadEvents`, whose leaf is
`foldRoundExtract`. -/
noncomputable def foldRoundKnowledgeStateFunction (hd : d + 1 = 2 ^ c)
    (hcard : 2 ^ c ≤ Fintype.card ι) (hrow : R.RowLiftCompat E j d)
    (hN : R.NonExceptionalWitnessLift E.dom j d A) (hword : FoldWordCompat R E j word word') :
    (oracleVerifier (foldRoundAt (B := B) R j)).KnowledgeStateFunction
      (W := fun _ _ => Fin (2 ^ (j + c)) → F) (foldRel R E (j + 1) (A - R.loss) word)
      (fun _ _ => foldRel R E j A word') :=
  badEventsKnowledgeStateFunction (foldRoundAt (B := B) R j)
    (foldRel R E (j + 1) (A - R.loss) word) (foldRel R E j A word')
    (foldRoundBadEvents R E j d A word) (foldRoundExtract R E j A word)
    (fun x tr w _ hout => foldRound_knowledgeTerminal R E j d A word word' hd hcard hrow hN hword
      x tr w hout)

/-- **The extractor of a folding round** reads the leaf `foldRoundExtract` back: along every
transcript the state function returns the message that the leaf extracts from the output
witness. -/
theorem foldRoundKnowledgeStateFunction_extractAlong (hd : d + 1 = 2 ^ c)
    (hcard : 2 ^ c ≤ Fintype.card ι) (hrow : R.RowLiftCompat E j d)
    (hN : R.NonExceptionalWitnessLift E.dom j d A) (hword : FoldWordCompat R E j word word')
    (x : FoldStmt R (j + 1 + c) × B.Data) (tr : OracleTranscript (foldRoundSpec R))
    (w : Fin (2 ^ (j + c)) → F) :
    (foldRoundKnowledgeStateFunction R E j d A word word' hd hcard hrow hN hword).extractAlong x tr
        w = some (foldRoundExtract R E j A word x tr w) := by
  unfold foldRoundKnowledgeStateFunction
  rw [badEventsKnowledgeStateFunction_extractAlong]

end StateFunction

/-! ## Errors and the bound of a round -/

section Bounds

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}
  {B : OracleBundle} (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (j d A : ℕ)
  (word : FoldStmt R (j + 1 + c) × B.Data → ι → Fin (2 ^ (j + 1)) → F)

/-- **The error of a folding round**: `0` at the pre-challenge, `e` at the challenge. -/
def foldRoundError (e : ℝ≥0∞) : ChallengeNode oracleRoles (foldRoundSpec R) → ℝ≥0∞ :=
  fun nd => if nd.1 matches .inl _ then 0 else e

/-- **The error at the challenge of a round**: the mutual correlated agreement error `ε` plus the
claim error `claimDegree / |F|` for each of the `L` candidates. -/
noncomputable def foldChalError (ε : ℝ≥0∞) (L : ℕ) : ℝ≥0∞ :=
  ε + L * R.claimDegree / Fintype.card F

variable [SampleableType R.Chal]

/-- **The bound at the challenge of a round.** Let `McaBoundAt` hold with error `ε`, let the claim
bound hold at `j`, and let the list of candidates of the input have at most `L` members. Then for
every pre-challenge and message, a uniform challenge is bad with probability at most
`ε + L * claimDegree / |F|`. The first term bounds the exceptional challenges. The second is the
union over the candidates of `ClaimSoundness`. -/
theorem prob_foldRoundBad_le {ε : ℝ≥0∞} (hmca : R.McaBoundAt E.dom j d A ε)
    (hclaim : R.ClaimSoundness j) (x : FoldStmt R (j + 1 + c) × B.Data) {L : ℕ}
    (hL : (candidates E.toEvaluableCode (j + 1) (A - R.loss) (word x)).card ≤ L)
    (pre : R.PreChal) (msg : R.Msg) :
    Pr{let ch ← $ᵗ R.Chal}[foldChalBad R E j d A word x pre msg ch] ≤
      foldChalError R ε L := by
  classical
  unfold foldChalBad foldChalError
  refine (prEvent_or_le _ _ _).trans (add_le_add ?_ ?_)
  · rw [SampleableType.prEvent_uniformSample]
    exact hmca pre (fun v y => word x y v)
  · rw [mul_div_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) zero_le)
    refine prEvent_exists_finset_le_card_mul _ _ _ fun m _ => ?_
    let cl := x.1.claim.cast (Nat.add_right_comm j 1 c)
    let m' := castMsg (Nat.add_right_comm j 1 c) m
    by_cases h : cl.Holds m' ∧ msg = R.honestMsg pre cl.weight m'
    · exact (prEvent_mono _ _ (fun _ => False) fun _ he => he.1 h).trans
        ((prEvent_false _).le.trans zero_le)
    · refine (prEvent_and_le_right _ _ _).trans ?_
      rw [SampleableType.prEvent_uniformSample]
      convert hclaim pre cl m' msg h using 1
      congr! 4

variable [SampleableType R.PreChal]
  (word' : FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F)

/-- **The state function of a folding round is locally bounded**, with the uniform sampler, error
`0` at the pre-challenge, and error `ε + L * claimDegree / |F|` at the challenge. -/
theorem foldRoundKnowledgeStateFunction_locallyBounded {ε : ℝ≥0∞}
    (hd : d + 1 = 2 ^ c) (hcard : 2 ^ c ≤ Fintype.card ι) (hrow : R.RowLiftCompat E j d)
    (hN : R.NonExceptionalWitnessLift E.dom j d A) (hword : FoldWordCompat R E j word word')
    (hmca : R.McaBoundAt E.dom j d A ε) (hclaim : R.ClaimSoundness j) {L : ℕ}
    (hL : ∀ y, (candidates E.toEvaluableCode (j + 1) (A - R.loss) (word y)).card ≤ L) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (foldRoundKnowledgeStateFunction R E j d A word word' hd hcard hrow hN hword)
      ⟨uniformDraw (foldRoundSpec R)⟩ (foldRoundError R (foldChalError R ε L)) := by
  unfold foldRoundKnowledgeStateFunction
  refine locallyBoundedOfNodes_badEventsKnowledgeStateFunction _ _ _ _ _ ?_ _
  exact fun x => ⟨(prEvent_false _).le, fun pre _ msg =>
    ⟨prob_foldRoundBad_le R E j d A word hmca hclaim x (hL x) pre msg, fun _ _ => trivial⟩⟩

/-- **Round-by-round knowledge soundness of one folding round**, from
`foldRel E (j + 1) (A - R.loss) word` to `foldRel E j A word'`, with the uniform sampler, error `0`
at the pre-challenge, and error `ε + L * claimDegree / |F|` at the challenge. The hypotheses are
the security properties of the round (`SecurityProperties`), the row-lift compatibility `hrow`,
the bound `McaBoundAt` with error `ε`, the compatibility `hword` of the words, the degree relation
`d + 1 = 2 ^ c`, and the bound `L` on the candidate lists of the input. The extractor is
`foldRoundExtract`. -/
theorem foldRound_rbrKnowledgeSoundness {ε' : ℕ → ℕ → ℕ → ℝ≥0∞} {ε : ℝ≥0∞}
    (hsec : R.SecurityProperties E ε') (hd : d + 1 = 2 ^ c) (hcard : 2 ^ c ≤ Fintype.card ι)
    (hrow : R.RowLiftCompat E j d) (hmca : R.McaBoundAt E.dom j d A ε)
    (hword : FoldWordCompat R E j word word') {L : ℕ}
    (hL : ∀ y, (candidates E.toEvaluableCode (j + 1) (A - R.loss) (word y)).card ≤ L) :
    (oracleVerifier (foldRoundAt (B := B) R j)).rbrKnowledgeSoundnessOfNodes
      (foldRel R E (j + 1) (A - R.loss) word) (fun _ _ => foldRel R E j A word')
      ⟨uniformDraw (foldRoundSpec R)⟩ (foldRoundError R (foldChalError R ε L)) := by
  have hN := hsec.nonExceptionalWitnessLift j d A
  exact (OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff_exists_locallyBounded ..).mpr
    ⟨foldRoundKnowledgeStateFunction R E j d A word word' hd hcard hrow hN hword,
      foldRoundKnowledgeStateFunction_locallyBounded R E j d A word word' hd hcard hrow hN
        hword hmca (hsec.claimSoundness j) hL⟩

end Bounds

/-! ## The folding loop -/

section Loop

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] {c : ℕ}
  {B : OracleBundle} (R : FoldingRound F ι c) (E : ProductEncoding F c ι)

/-- **The output relation of the folding loop.** The loop ends with a statement and a witness cast
from `0 + c` to `c` bits. This is `foldRel E 0 A word` read through the cast. -/
def foldLoopOutRel (A : ℕ) (word : FoldStmt R (0 + c) × B.Data → ι → Fin (2 ^ 0) → F) :
    OracleVerifier.Output (FoldStmt R c) B → (Fin (2 ^ c) → F) → Prop :=
  fun out w => foldRel R E 0 A word (out.1.cast (Nat.zero_add c).symm, out.2)
    (castMsg (Nat.zero_add c).symm w)

/-- **The errors of the folding loop**: the error `e j` at the challenge of round `j`, and `0` at
the pre-challenges. -/
def foldLoopError (k : ℕ) (e : ℕ → ℝ≥0∞) :
    ChallengeNode oracleRoles (foldLoopSpec R k) → ℝ≥0∞ :=
  repeatDownNodes (M := fun _ => ℝ≥0∞) k OracleProtocolSpec.done
    (fun j nd => foldRoundError R (e j) nd) fun _ => 0

variable [SampleableType R.PreChal] [SampleableType R.Chal]

/-- **Round-by-round knowledge soundness of the folding loop.** Let the thresholds be
`thr : ℕ → ℕ` with `thr (j + 1) = thr j - R.loss`, and let `word j` be the word of row level `j`,
with the word of level `j` the fold of the word of level `j + 1`. Let every round satisfy
`RowLiftCompat`, let round `j` have `McaBoundAt` with error `ε j`, and let the candidate lists of
the input of round `j` have at most `L j` members. Then the loop is round-by-round knowledge sound
from `foldRel E k (thr k) (word k)` to `foldLoopOutRel` at `thr 0`, with the uniform sampler. The
error at the challenge of round `j` is `ε j + L j * claimDegree / |F|`, and at its pre-challenge
`0`. The proof is `Choreo.rbrKnowledgeSoundness_repeatDown_uniform` over
`foldRound_rbrKnowledgeSoundness`. -/
theorem foldLoop_rbrKnowledgeSoundness {ε' : ℕ → ℕ → ℕ → ℝ≥0∞} (hsec : R.SecurityProperties E ε')
    (d : ℕ) (hd : d + 1 = 2 ^ c) (hcard : 2 ^ c ≤ Fintype.card ι) (k : ℕ) (thr : ℕ → ℕ)
    (hthr : ∀ j, thr (j + 1) = thr j - R.loss)
    (word : (j : ℕ) → FoldStmt R (j + c) × B.Data → ι → Fin (2 ^ j) → F)
    (hrow : ∀ j, R.RowLiftCompat E j d)
    (hword : ∀ j, FoldWordCompat R E j (word (j + 1)) (word j)) (ε : ℕ → ℝ≥0∞) (L : ℕ → ℕ)
    (hmca : ∀ j, R.McaBoundAt E.dom j d (thr j) (ε j))
    (hL : ∀ j y, (candidates E.toEvaluableCode (j + 1) (thr (j + 1)) (word (j + 1) y)).card ≤
      L j) :
    (oracleVerifier (foldLoop (B := B) R k)).rbrKnowledgeSoundnessOfNodes
      (foldRel R E k (thr k) (word k)) (fun _ _ => foldLoopOutRel R E (thr 0) (word 0))
      ⟨uniformDraw (foldLoopSpec R k)⟩
      (foldLoopError R k fun j => foldChalError R (ε j) (L j)) := by
  unfold foldLoop foldLoopError
  refine rbrKnowledgeSoundness_repeatDown_uniform (T := fun j => FoldStmt R (j + c))
    (B := fun _ => B) (W := fun j => Fin (2 ^ (j + c)) → F)
    (Wit := fun j => Fin (2 ^ (j + c)) → F) (p := fun _ => foldRoundSpec R)
    (q := OracleProtocolSpec.done) (relOut := foldLoopOutRel R E (thr 0) (word 0)) k
    (fun j => foldRoundAt R j) _ (fun j => foldRel R E j (thr j) (word j))
    (fun j => foldRoundError R (foldChalError R (ε j) (L j))) (εTail := fun _ => 0) ?_ ?_
  · intro j
    rw [hthr]
    apply foldRound_rbrKnowledgeSoundness R E j d (thr j) _ _ hsec hd hcard (hrow j)
      (hmca j) (hword j)
    rw [← hthr]
    exact hL j
  · refine oracleVerifier_rbrKnowledgeSoundness_of_badEvents _ _ _ _ _ (fun _ => .done)
      (fun _ _ w => castMsg (Nat.zero_add c).symm w) (fun _ => trivial) ?_
    intro x tr w _ hout
    have hcast {n n' : ℕ} (h : n = n') (s : FoldStmt R n) : (s.cast h).cast h.symm = s := by
      subst h
      rfl
    change foldRel R E 0 (thr 0) (word 0)
      (((x.1.cast (Nat.zero_add c)).cast (Nat.zero_add c).symm), x.2)
      (castMsg (Nat.zero_add c).symm w) at hout
    rw [hcast] at hout
    exact Or.inl hout

end Loop

end Whir
