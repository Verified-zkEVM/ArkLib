/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Soundness
public import ArkLib.Interactive.Security.Implications.BadEvents
public import ArkLib.ProofSystem.Fri.Choreo.Protocol
public import ArkLib.ProofSystem.Fri.ErrorBounds
public import ArkLib.Data.Probability.Instances

/-!
# Soundness of FRI

The verifier of `fri ω s hs d l`, with every challenge drawn uniformly, is round-by-round sound and
sound for proximity to the initial Reed–Solomon code. An input is in the language
`proximityLanguage ω s d δ` when its word, on the domain `ω`, has relative distance less than `δ`
from a codeword of degree less than `2 ^ (∑ j, s j) * d`. FRI outputs the `k + 1` challenges, the
final polynomial and the history of the `k + 1` committed words. The output language is
`Set.univ`. The soundness game counts every run that the verifier accepts, whatever these outputs
are, and checks no relation on them.

The proof follows the block round by round. Each round is round-by-round sound between two
languages, with one bad event at its challenge (`Choreo.oracleVerifier_rbrSoundness_of_badEvents`).

* **Fold round `i`** goes from `boundaryLanguage i` to `boundaryLanguage (i + 1)`. The language at
  boundary `i` is the complement of `SafeBoundary i`: the input word is far from the code and no
  fold before `i` was bad. The challenge `β` is bad when `FoldingAgreementFailure` holds for the
  last word of the history with `β` (`FoldBad`). The event depends on that word and `β` only. Its
  probability is at most `foldingError i`, the MCA error of the fold (`prob_foldBad_le`).
* **The final fold** goes from `boundaryLanguage k` to `finalLanguage`, the complement of
  `SafeFinal`. `SafeFinal` says that the input word is far from the code, no fold was bad and the
  final polynomial passes the degree check. Its challenge is bad as at a fold round, with
  probability at most `foldingError k`.
* **The query round** goes from `finalLanguage` to `Set.univ`. The query vector `zs` is bad when
  every fold check `foldConsistent` holds at every query (`QueryChecksPass`). If no fold was bad
  and the input word is `δ`-far from the code, the checks pass at a fraction at most `1 - min θ δ`
  of the positions (`card_filter_foldConsistent_div_le`). The `l` uniform positions then all pass
  with probability at most `ENNReal.ofReal (1 - min θ δ) ^ l` (`prob_queryChecksPass_le`).

`Choreo.rbrSoundness_bind` composes the final fold and the query round, and
`Choreo.rbrSoundness_repeatUp_uniform` puts the fold rounds in front of them. At boundary `0` no
fold has happened, and the language is `proximityLanguage` (`boundaryLanguage_zero`). Soundness
follows by `Choreo.soundness_of_rbrSoundness_le`: every path meets each fold and the query vector
once, and the errors along it sum to the total error (`sum_challengeNodesOn_friRbrError_le`).

## Main definitions

* `Fri.Choreo.proximityLanguage`: the inputs within relative distance `δ` of the initial code.
* `Fri.Choreo.FoldBad`, `Fri.Choreo.QueryChecksPass`: the events at a fold and at the queries.
* `Fri.Choreo.boundaryLanguage`, `Fri.Choreo.finalLanguage`: the languages between the rounds.
* `Fri.Choreo.friRbrError`: the error `foldingError j` at the challenge of fold `j` and
  `ENNReal.ofReal (1 - min θ δ) ^ l` at the query vector.

## Main statements

* `Fri.Choreo.foldRound_rbrSoundness`, `Fri.Choreo.finalFold_rbrSoundness`,
  `Fri.Choreo.queryRound_rbrSoundness`: round-by-round soundness of each round.
* `Fri.Choreo.fri_rbrSoundness`: round-by-round soundness of `fri` with errors `friRbrError`.
* `Fri.Choreo.fri_soundness`: soundness of `fri` with error
  `∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`.

## Implementation notes

`Choreo.rbrSoundness_repeatUp_uniform` indexes the languages of a loop by `ℕ`. The wrapper
`boundaryLanguageNat` gives it `boundaryLanguage i` at the boundaries `i ≤ k`, and every input
after them, where no round of FRI runs (`boundaryLanguageNat_of_lt`).

## References

* [Ben-Sasson, E., Bentov, I., Horesh, Y., Riabzev, M., *Fast Reed–Solomon Interactive Oracle
  Proofs of Proximity*][BBHR18]
* [Garreta, A., Mohnblatt, N., Wagner, B., *A Simplified Round-by-round Soundness Proof
  of FRI*][GMW25]
-/

@[expose] public section

namespace Fri.Choreo

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp ReedSolomon
  ProximityGap
open PFunctor FreeM
open CosetFftDomainClass (sqFoldMapGen)
open scoped ENNReal NNReal ProbabilityTheory

variable {F : Type} [Field F] [DecidableEq F]
variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (l : ℕ) (θ δ : ℝ)

/-! ### The language and the events -/

/-- **The inputs close to the initial code.** The input word, read on the domain `ω`, has relative
distance less than `δ` from some evaluation on `ω` of a polynomial of degree less than
`2 ^ (∑ j, s j) * d`. The statement, the empty list of challenges, plays no role. -/
def proximityLanguage : Set ((Fin 0 → F) × (historySlot F 0).bundle.Data) :=
  {x | ∃ u ∈ code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)),
    (Code.relHammingDist (fun z => x.2 0 (ω z)) u : ℝ) < δ}

/-- **The bad event of fold `j`.** The challenge `β` of fold `j` is bad for the word `f` when
`FoldingAgreementFailure` holds. Its arguments are `f`, read on the domain
`ω.subdomain (foldingPrefix s j)` of word `j`, the exponent `s j`, the degree bound
`foldingDegree s d (j + 1)` and the radius `θ`. The failure asks for a set of at least a
`1 - θ` fraction of the next domain with two properties. The fold of `f` with `β` agrees with
the next code on this set. This agreement does not lift to an agreement of `f` with the current
code. -/
def FoldBad (j : Fin (k + 1)) (f : F → F) (β : F) : Prop :=
  FoldingAgreementFailure (ω.subdomain (foldingPrefix s j.castSucc))
    (fun z => f (ω.subdomain (foldingPrefix s j.castSucc) z)) (s j) (foldingDegree s d j.succ) θ β

/-- **The event of the query vector.** The final polynomial `q` has degree less than `d`. The
fold check `foldConsistent` of the words `w`, the challenges `α` and `q` holds at every level of
every query `zs m`. These are the checks that the final fold and the query round make. -/
def QueryChecksPass (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F) (q : CPolynomial F)
    (zs : Fin l → Fin (2 ^ n)) : Prop :=
  q.natDegree < (d : ℕ) ∧ ∀ m i, foldConsistent ω s hs w α q (zs m) i = true

/-- **A round boundary with no bad event so far.** At boundary `i`, `x.1` is the list of
challenges and `x.2` is the history of `i + 1` words. The input word `x.2 0` has relative distance
at least `δ` from every codeword of the initial code. No fold `j < i` was bad for its word `x.2 j`
and its challenge `x.1 j`. -/
def SafeBoundary (i : Fin (k + 1)) (x : (Fin i → F) × (Fin (i + 1) → F → F)) : Prop :=
  (∀ u ∈ code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)),
    δ ≤ (Code.relHammingDist (fun z => x.2 0 (ω z)) u : ℝ)) ∧
  ∀ j : Fin i, ¬ FoldBad ω s d θ (Fin.castLE i.isLt.le j) (x.2 j.castSucc) (x.1 j)

/-! ### The fold bound -/

variable [SampleableType F]

/-- **The fold bound.** For every word `f`, a uniform challenge is bad at fold `j` with probability
at most `foldingError j` (`foldingAgreementFailure_prob_le_powers`). -/
theorem prob_foldBad_le (j : Fin (k + 1)) (f : F → F) :
    Pr{let β ← $ᵗ F}[FoldBad ω s d θ j f β] ≤ (foldingError (ω := ω) s d θ j : ℝ≥0∞) := by
  rw [foldingError, ENNReal.coe_toNNReal (CoreDefinitions.mcaError_ne_top _ _ _)]
  exact foldingAgreementFailure_prob_le_powers _ _ θ

/-! ### The query bound -/

omit [Field F] [DecidableEq F] [SampleableType F] in
/-- The words with the final polynomial appended: word `i + 1` is word `i + 1` of `w` if `i < k`,
and the evaluation `g` of the final polynomial if `i = k`. -/
private theorem snoc_succ_apply (w : Fin (k + 1) → F → F) (g : F → F) (i : Fin (k + 1)) (x : F) :
    Fin.snoc (α := fun _ => F → F) w g i.succ x =
      if h : (i : ℕ) < k then w ⟨i + 1, Nat.succ_lt_succ h⟩ x else g x := by
  split_ifs with h
  · rw [show i.succ = Fin.castSucc ⟨i + 1, by omega⟩ from Fin.ext rfl, Fin.snoc_castSucc]
  · rw [show i.succ = Fin.last (k + 1) from Fin.ext (by simp; omega), Fin.snoc_last]

omit [SampleableType F] in
/-- **Accepting positions agree with a codeword.** Suppose no fold is bad for the words `w` and the
challenges `α`, and the final polynomial `q` has degree less than `d`. Let `S` be a set of at
least a `1 - θ` fraction of the domain. If the fold checks hold at every level for every position
of `S`, then a codeword of the initial code agrees with the input word `w 0` on `S`. The local
check bridge `roundConsistencyCheck_eq_foldValue` turns each check into a fold equation, and
`exists_polynomial_agree_on_schedule` lifts the final polynomial back to the input word. -/
theorem exists_codeword_agree_of_foldConsistent (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) (hsafe : ∀ j, ¬ FoldBad ω s d θ j (w j) (α j))
    (hq : q.natDegree < (d : ℕ)) (S : Finset (Fin (2 ^ n)))
    (hS : ∀ z ∈ S, ∀ i, foldConsistent ω s hs w α q z i = true)
    (hlarge : (2 ^ n : ℝ) * (1 - θ) ≤ S.card) :
    ∃ u ∈ code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)), ∀ z ∈ S, u z = w 0 (ω z) := by
  let W : Fin (k + 2) → F → F := Fin.snoc (α := fun _ => F → F) w fun x => q.eval x
  have hW : ∀ i : Fin (k + 1), W i.castSucc = w i := fun i => Fin.snoc_castSucc ..
  have hWsucc : ∀ (i : Fin (k + 1)) (x : F), W i.succ x =
      if h : (i : ℕ) < k then w ⟨i + 1, Nat.succ_lt_succ h⟩ x else q.eval x :=
    fun i x => snoc_succ_apply w _ i x
  have hcheck : ∀ z ∈ S, ∀ i : Fin (k + 1),
      foldValue (ω.subdomain (foldingPrefix s i.castSucc))
        (fun y => W i.castSucc (ω.subdomain (foldingPrefix s i.castSucc) y))
        (s i).val (α i) (ω z ^ (2 ^ foldingPrefix s i.succ)) =
      W i.succ (ω z ^ (2 ^ foldingPrefix s i.succ)) := by
    intro z hz i
    rw [hW, hWsucc]
    exact (RoundConsistency.roundConsistencyCheck_eq_foldValue
      (ω.subdomain (foldingPrefix s i.castSucc)) (fun y => w i (ω.subdomain _ y))
      ⟨fiberIndex (le_sub_foldingPrefix s hs i) (sqFoldMapGen (i := foldingPrefix s i.castSucc) z),
        fiberIndex_injective _ _⟩
      (foldPoint ω s z i) (α i) _ (fiberPoint_pow ω s hs z i)).mp (hS z hz i)
  obtain ⟨p, hp, hagree⟩ := exists_polynomial_agree_on_schedule s d ω hs W α θ
    (fun i => by rw [hW]; exact hsafe i) S hlarge q.toPoly
    (by simpa only [CPolynomial.natDegree_toPoly] using hq) (fun z _ => by
      simp only [W, Fin.snoc_last, CPolynomial.eval_toPoly]) hcheck 0
  refine ⟨fun z => p.eval (ω z), ?_, fun z hz => ?_⟩
  · rw [mem_code_iff_exists_polynomial_of_ne_zero]
    exact ⟨p, by simpa [foldingDegree] using hp, rfl⟩
  · have h := hagree z hz
    rw [foldingPrefix_zero, pow_zero, pow_one, show (0 : Fin (k + 2)) = Fin.castSucc 0 from rfl,
      hW] at h
    exact h

omit [SampleableType F] in
/-- **The density of the accepting positions.** Suppose no fold is bad, the final polynomial has
degree less than `d`, and the input word has relative distance at least `δ` from the initial code.
Then the fold checks hold at every level at a fraction at most `1 - min θ δ` of the positions. -/
theorem card_filter_foldConsistent_div_le (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) (hsafe : ∀ j, ¬ FoldBad ω s d θ j (w j) (α j))
    (hq : q.natDegree < (d : ℕ))
    (hdist : ∀ u ∈ code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)),
      δ ≤ (Code.relHammingDist (fun z => w 0 (ω z)) u : ℝ)) :
    ((Finset.univ.filter fun z => ∀ i, foldConsistent ω s hs w α q z i = true).card : ℝ) /
      2 ^ n ≤ 1 - min θ δ :=
  accepting_density_le_of_agreement ω (fun z => w 0 (ω z)) _ θ δ
    (exists_codeword_agree_of_foldConsistent ω s hs d θ w α q hsafe hq _
      fun _ hz => (Finset.mem_filter.mp hz).2) hdist

omit [SampleableType F] in
/-- **The query bound.** Suppose no fold is bad and the input word has relative distance at least
`δ` from the initial code. Then `l` independent uniform positions pass the degree check and every
fold check with probability at most `ENNReal.ofReal (1 - min θ δ) ^ l`. -/
theorem prob_queryChecksPass_le (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) (hsafe : ∀ j, ¬ FoldBad ω s d θ j (w j) (α j))
    (hdist : ∀ u ∈ code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)),
      δ ≤ (Code.relHammingDist (fun z => w 0 (ω z)) u : ℝ)) :
    Pr{let zs ← $ᵗ (Fin l → Fin (2 ^ n))}[QueryChecksPass ω s hs d l w α q zs] ≤
      ENNReal.ofReal (1 - min θ δ) ^ l := by
  classical
  by_cases hq : q.natDegree < (d : ℕ)
  · let S := Finset.univ.filter fun z => ∀ i, foldConsistent ω s hs w α q z i = true
    rw [prEvent_congr _ _ (fun zs => ∀ m, zs m ∈ S) fun zs => by
      simp only [QueryChecksPass, hq, true_and, S, Finset.mem_filter, Finset.mem_univ]]
    rw [Probability.prob_uniform_pi_mem_finset_eq]
    refine pow_le_pow_left' ?_ l
    have h := ENNReal.ofReal_le_ofReal
      (card_filter_foldConsistent_div_le ω s hs d θ δ w α q hsafe hq hdist)
    simpa [ENNReal.ofReal_div_of_pos, show (0 : ℝ) < 2 ^ n by positivity] using h
  · rw [prEvent_congr _ _ (fun _ => False) fun zs => by simp only [QueryChecksPass, hq,
      false_and], prEvent_const_of_not _ not_false]
    exact zero_le

/-! ### The rounds -/

section rounds

omit [SampleableType F]

/-- **The bad events of fold round `i`**, from the challenges `x.1` and the history `x.2` at
boundary `i`. The challenge `β` is bad when `FoldBad` holds for the last word `x.2 i` at fold `i`.
The committed word has no event. -/
def foldBadEvents (i : Fin k) (x : (Fin i → F) × (Fin (i + 1) → F → F)) :
    BadEventTree oracleRoles (foldProtocolSpec F) :=
  .oracleChallenge (fun β => FoldBad ω s d θ i.castSucc (x.2 (Fin.last i)) β) fun _ =>
    .oracle fun _ => .done

/-- A fold round with no bad event takes a safe boundary to a safe boundary. -/
theorem safeBoundary_foldRound (i : Fin k) (x : (Fin i → F) × (Fin (i + 1) → F → F))
    (tr : OracleTranscript (foldProtocolSpec F)) (hx : SafeBoundary ω s d θ δ i.castSucc x)
    (hocc : ¬ (foldBadEvents ω s d θ i x).Occurs tr) :
    SafeBoundary ω s d θ δ i.succ ((foldRound s i x.1).eval x.2 tr).2 := by
  obtain ⟨α, w⟩ := x
  obtain ⟨β, g, ⟨⟩⟩ := tr
  have hβ : ¬ FoldBad ω s d θ i.castSucc (w (Fin.last i)) β := fun h => hocc (.inl h)
  change SafeBoundary ω s d θ δ i.succ (Fin.snoc α β, Fin.snoc (α := fun _ => F → F) w g)
  refine ⟨fun u hu => ?_, fun j => ?_⟩
  · dsimp only
    rw [show (0 : Fin (↑i + 1 + 1)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
    exact hx.1 u hu
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact hβ
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact hx.2 j

omit [Field F] [DecidableEq F] in
variable (F) in
/-- The sum of a constant error `e` along a path of a fold round is at most `e`: the path meets
one challenge. -/
theorem sum_challengeNodesOn_foldProtocolSpec_le (e : ℝ≥0∞) (path : Path (foldProtocolSpec F)) :
    ∑ c ∈ challengeNodesOn oracleRoles (foldProtocolSpec F) path, (fun _ => e) c ≤ e := by
  rcases path with ⟨_, _, ⟨⟩⟩
  rw [sum_challengeNodesOn_receiver (h := rfl), sum_challengeNodesOn_sender (h := rfl),
    challengeNodesOn_pure, Finset.sum_empty, add_zero]

omit [DecidableEq F] in
variable (F) in
/-- The sum of a constant error `e` along a path of the final fold is at most `e`: the path meets
one challenge. -/
theorem sum_challengeNodesOn_finalProtocolSpec_le (e : ℝ≥0∞) (path : Path (finalProtocolSpec F)) :
    ∑ c ∈ challengeNodesOn oracleRoles (finalProtocolSpec F) path, (fun _ => e) c ≤ e := by
  rcases path with ⟨_, _, ⟨⟩⟩
  rw [sum_challengeNodesOn_receiver (h := rfl), sum_challengeNodesOn_sender (h := rfl),
    challengeNodesOn_pure, Finset.sum_empty, add_zero]

variable (n) in
/-- The sum of a constant error `e` along a path of the query round is at most `e`: the path meets
one challenge. -/
theorem sum_challengeNodesOn_queryProtocolSpec_le (e : ℝ≥0∞) (path : Path (queryProtocolSpec n l)) :
    ∑ c ∈ challengeNodesOn oracleRoles (queryProtocolSpec n l) path, (fun _ => e) c ≤ e := by
  rcases path with ⟨_, ⟨⟩⟩
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

/-- **The language at boundary `i`**: the challenges and histories at boundary `i` that are not
safe (`SafeBoundary`). The input word is `δ`-close to the initial code, or some fold before
boundary `i` was bad. Fold round `i` is round-by-round sound from boundary `i` to boundary `i + 1`
(`foldRound_rbrSoundness`), and at boundary `0` the language is `proximityLanguage`
(`boundaryLanguage_zero`). -/
def boundaryLanguage (i : Fin (k + 1)) : Set ((Fin i → F) × (Fin (i + 1) → F → F)) :=
  {x | ¬ SafeBoundary ω s d θ δ i x}

/-- At boundary `0` no fold has happened, and the language is `proximityLanguage`: the inputs that
are `δ`-close to the initial code. -/
theorem boundaryLanguage_zero : boundaryLanguage ω s d θ δ 0 = proximityLanguage ω s d δ := by
  ext x
  simp only [boundaryLanguage, SafeBoundary, proximityLanguage, Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra h'
    refine h ⟨fun u hu => ?_, fun j => absurd j.isLt (by simp)⟩
    exact not_lt.mp fun hlt => h' ⟨u, hu, hlt⟩
  · rintro ⟨u, hu, hlt⟩ ⟨hfar, -⟩
    exact absurd hlt (not_lt.mpr (hfar u hu))

/-- **The boundary language, indexed by `ℕ`**: `boundaryLanguage ω s d θ δ i` for `i ≤ k`, and every
input after it. The composition theorem `Choreo.rbrSoundness_repeatUp_uniform` indexes the
boundary languages of a loop by `ℕ`. Only the boundaries `0, …, k` occur in FRI
(`boundaryLanguageNat_of_lt`). -/
def boundaryLanguageNat (i : ℕ) : Set ((Fin i → F) × (Fin (i + 1) → F → F)) :=
  if h : i < k + 1 then boundaryLanguage ω s d θ δ ⟨i, h⟩ else Set.univ

/-- At a boundary `i ≤ k`, the `ℕ`-indexed language is `boundaryLanguage ω s d θ δ i`. -/
theorem boundaryLanguageNat_of_lt (i : ℕ) (h : i < k + 1) :
    boundaryLanguageNat ω s d θ δ i = boundaryLanguage ω s d θ δ ⟨i, h⟩ :=
  dite_eq_left h

/-- **The statement after the final fold with no bad event.** Here `x.1.1` is the list of
challenges, `x.1.2` is the final polynomial and `x.2` is the history of `k + 1` words. The input
word has relative distance at least `δ` from every codeword of the initial code. No fold `j ≤ k`
was bad for its word and its challenge, and the final polynomial has degree less than `d`. The
query round accepts such a statement with probability at most
`ENNReal.ofReal (1 - min θ δ) ^ l` (`prob_queryChecksPass_le`). -/
def SafeFinal (x : FinalStatement F k × (Fin (k + 1) → F → F)) : Prop :=
  (∀ u ∈ code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)),
    δ ≤ (Code.relHammingDist (fun z => x.2 0 (ω z)) u : ℝ)) ∧
  (∀ j, ¬ FoldBad ω s d θ j (x.2 j) (x.1.1 j)) ∧ x.1.2.natDegree < (d : ℕ)

/-- **The language after the final fold**: the statements and histories that are not safe
(`SafeFinal`). The final fold is round-by-round sound from boundary `k` to this language
(`finalFold_rbrSoundness`), and the query round from this language to every output
(`queryRound_rbrSoundness`). -/
def finalLanguage : Set (FinalStatement F k × (Fin (k + 1) → F → F)) :=
  {x | ¬ SafeFinal ω s d θ δ x}

/-- **The bad events of the final fold**, from the challenges `x.1` and the history `x.2` at
boundary `k`. The final challenge `β` is bad when `FoldBad` holds for the last word `x.2 k` at
fold `k`. -/
def finalBadEvents (x : (Fin k → F) × (Fin (k + 1) → F → F)) :
    BadEventTree oracleRoles (finalProtocolSpec F) :=
  .oracleChallenge (fun β => FoldBad ω s d θ (Fin.last k) (x.2 (Fin.last k)) β) fun _ =>
    .message fun _ => .done

/-- **The bad event of the query round**, from the statement `((α, q), w)`. The query vector `zs`
is bad when `QueryChecksPass` holds: `q` has degree less than `d` and every fold check passes at
every query. -/
def queryBadEvents (x : FinalStatement F k × (Fin (k + 1) → F → F)) :
    BadEventTree oracleRoles (queryProtocolSpec n l) :=
  .oracleChallenge (fun zs => QueryChecksPass ω s hs d l x.2 x.1.1 x.1.2 zs) fun _ => .done

variable [SampleableType F]

/-- **Round-by-round soundness of fold round `i`**, from boundary `i` to boundary `i + 1`, with the
uniform sampler and error `foldingError i`. From a safe boundary, the round's output is safe unless
its challenge is bad for the last word (`safeBoundary_foldRound`). The challenge is bad with
probability at most `foldingError i` (`prob_foldBad_le`). -/
theorem foldRound_rbrSoundness (i : Fin k) :
    (oracleVerifier (foldRound s i)).rbrSoundness (boundaryLanguage ω s d θ δ i.castSucc)
      (boundaryLanguage ω s d θ δ i.succ) ⟨uniformDraw (foldProtocolSpec F)⟩
      (fun _ => foldingError (ω := ω) s d θ i.castSucc) :=
  oracleVerifier_rbrSoundness_of_badEvents _ _ _ _ _ (foldBadEvents ω s d θ i)
    (fun _ _ => ⟨prob_foldBad_le ω s d θ i.castSucc _, fun _ _ _ => trivial⟩)
    fun x hx tr _ hout => by_contra fun hocc =>
      hout (safeBoundary_foldRound ω s d θ δ i x tr (not_not.mp hx) hocc)

/-- **Round-by-round soundness of the final fold**, from boundary `k` to `finalLanguage`, with the
uniform sampler and error `foldingError k`. From a safe boundary, if the final challenge is not bad
for the last word and the degree check passes, the output is safe (`SafeFinal`). -/
theorem finalFold_rbrSoundness :
    (oracleVerifier (finalFold s d)).rbrSoundness (boundaryLanguage ω s d θ δ (Fin.last k))
      (finalLanguage ω s d θ δ) ⟨uniformDraw (finalProtocolSpec F)⟩
      (fun _ => foldingError (ω := ω) s d θ (Fin.last k)) := by
  refine oracleVerifier_rbrSoundness_of_badEvents _ _ _ _ _ (finalBadEvents ω s d θ)
    (fun _ _ => ⟨prob_foldBad_le ω s d θ (Fin.last k) _, fun _ _ _ => trivial⟩)
    fun x hx tr hchecks hout => ?_
  obtain ⟨α, w⟩ := x
  obtain ⟨β, q, ⟨⟩⟩ := tr
  have hsafe := not_not.mp hx
  rw [eval_finalFold] at hchecks hout
  by_contra hocc
  have hβ : ¬ FoldBad ω s d θ (Fin.last k) (w (Fin.last k)) β := fun h => hocc (.inl h)
  refine hout ⟨hsafe.1, fun j => ?_, by simpa using hchecks _ List.mem_cons_self⟩
  dsimp only
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact hβ
  | cast j =>
    rw [Fin.snoc_castSucc]
    exact hsafe.2 j

omit [SampleableType F] in
/-- **Round-by-round soundness of the query round**, from `finalLanguage` to every output, with the
uniform sampler and error `ENNReal.ofReal (1 - min θ δ) ^ l`. From a safe statement, the round
accepts only if every fold check passes at every query, which happens with probability at most
`ENNReal.ofReal (1 - min θ δ) ^ l` (`prob_queryChecksPass_le`). -/
theorem queryRound_rbrSoundness :
    (oracleVerifier (queryRound ω s hs l)).rbrSoundness (finalLanguage ω s d θ δ) Set.univ
      ⟨uniformDraw (queryProtocolSpec n l)⟩ (fun _ => ENNReal.ofReal (1 - min θ δ) ^ l) := by
  refine oracleVerifier_rbrSoundness_of_badEvents _ _ _ _ _ (queryBadEvents ω s hs d l)
    (fun x hx => ⟨prob_queryChecksPass_le ω s hs d l θ δ x.2 x.1.1 x.1.2 (not_not.mp hx).2.1
      (not_not.mp hx).1, fun _ _ => trivial⟩)
    fun x hx tr hchecks _ => ?_
  obtain ⟨⟨α, q⟩, w⟩ := x
  obtain ⟨zs, ⟨⟩⟩ := tr
  rw [eval_queryRound] at hchecks
  refine Or.inl ⟨(not_not.mp hx).2.2, fun m i => ?_⟩
  simpa using hchecks _ (List.mem_flatMap.mpr ⟨m, List.mem_finRange m,
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)

end rounds

/-! ### The whole protocol -/

section fri

/-- **The errors of the final fold and the query round**: `foldingError k` at the final challenge
and `ENNReal.ofReal (1 - min θ δ) ^ l` at the query vector. -/
noncomputable def finalQueryError :
    ChallengeNode oracleRoles (FreeM.append (finalProtocolSpec F) fun _ => queryProtocolSpec n l) →
      ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (finalProtocolSpec F) (fun _ => queryProtocolSpec n l)
    (fun _ => foldingError (ω := ω) s d θ (Fin.last k))
    fun _ _ => ENNReal.ofReal (1 - min θ δ) ^ l

/-- **The round-by-round errors of FRI**, at the challenge nodes of `friProtocolSpec`: `foldingError i`
at the challenge of fold round `i`, `foldingError k` at the final challenge and
`ENNReal.ofReal (1 - min θ δ) ^ l` at the query vector. The base `1 - min θ δ` is clipped at `0`
by `ENNReal.ofReal` before the power. `Choreo.repeatNodes` places the errors of the rounds as
`fri` places the rounds. Every path meets each challenge once, and the error of a whole run is
their sum (`sum_challengeNodesOn_friRbrError_le`). -/
noncomputable def friRbrError : ChallengeNode oracleRoles (friProtocolSpec F n k l) → ℝ≥0∞ :=
  repeatNodes (M := fun _ => ℝ≥0∞) k _ (fun i _ => foldingError (ω := ω) s d θ i.castSucc)
    (finalQueryError ω s d l θ δ)

omit [DecidableEq F] in
/-- Every path of FRI meets each fold once and the query vector once: the errors `friRbrError`
along a path sum to at most `∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`. -/
theorem sum_challengeNodesOn_friRbrError_le (path : Path (friProtocolSpec F n k l)) :
    ∑ c ∈ challengeNodesOn oracleRoles (friProtocolSpec F n k l) path, friRbrError ω s d l θ δ c ≤
      ∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) + ENNReal.ofReal (1 - min θ δ) ^ l := by
  refine (sum_challengeNodesOn_repeatNodes_le k _ _ _
    (fun i => foldingError (ω := ω) s d θ i.castSucc)
    (foldingError (ω := ω) s d θ (Fin.last k) + ENNReal.ofReal (1 - min θ δ) ^ l)
    (fun i => sum_challengeNodesOn_foldProtocolSpec_le F _) (fun path' => ?_) path).trans_eq ?_
  · exact (sum_challengeNodesOn_combineDraw (finalProtocolSpec F) (fun _ => queryProtocolSpec n l) _ _
      path').le.trans (add_le_add (sum_challengeNodesOn_finalProtocolSpec_le F _ _)
        (sum_challengeNodesOn_queryProtocolSpec_le n l _ _))
  · rw [Fin.sum_univ_castSucc, add_assoc]

/-- **Round-by-round soundness of FRI.** The verifier of `fri`, with the uniform sampler of its
protocol, is round-by-round sound for inputs outside the strict `δ`-neighborhood of the initial
code (`proximityLanguage`). Its errors are `friRbrError`: `foldingError j` at the challenge of
fold `j` and `ENNReal.ofReal (1 - min θ δ) ^ l` at the query vector. The output language is
`Set.univ`.

The rounds are sound one by one, through the boundary languages `boundaryLanguage i`, then
`finalLanguage`, then `Set.univ`: `foldRound_rbrSoundness`, `finalFold_rbrSoundness` and
`queryRound_rbrSoundness`. `Choreo.rbrSoundness_bind` composes the final fold and the query round,
and `Choreo.rbrSoundness_repeatUp_uniform` puts the fold rounds in front. -/
theorem fri_rbrSoundness :
    (oracleVerifier (fri ω s hs d l)).rbrSoundness (proximityLanguage ω s d δ) Set.univ
      ⟨uniformDraw (friProtocolSpec F n k l)⟩ (friRbrError ω s d l θ δ) := by
  have h := rbrSoundness_repeatUp_uniform (T := fun i => Fin i → F)
    (B := fun i => (historySlot F i).bundle) (W := fun _ => CPolynomial F)
    (p := fun _ => foldProtocolSpec F) k (fun i x => foldRound s i x)
    (fun x => (finalFold s d x).bind fun y => queryRound ω s hs l y)
    (boundaryLanguageNat ω s d θ δ) (fun i _ => foldingError (ω := ω) s d θ i.castSucc)
    (εTail := finalQueryError ω s d l θ δ)
    (fun i => by
      rw [boundaryLanguageNat_of_lt ω s d θ δ i (by omega),
        boundaryLanguageNat_of_lt ω s d θ δ (i + 1) (by omega)]
      exact foldRound_rbrSoundness ω s d θ δ i)
    (by
      rw [boundaryLanguageNat_of_lt ω s d θ δ k (by omega), uniformDraw_append]
      exact rbrSoundness_bind _ _ (finalFold_rbrSoundness ω s d θ δ)
        (queryRound_rbrSoundness ω s hs d l θ δ))
  rw [boundaryLanguageNat_of_lt ω s d θ δ 0 (by omega)] at h
  rw [← boundaryLanguage_zero ω s d θ δ]
  exact h

/-- **Soundness of FRI.** For inputs outside the strict `δ`-neighborhood of the initial code, the
verifier of `fri`, with every challenge drawn uniformly, accepts with probability at most
`∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`. The output language is `Set.univ`. The
bound is `fri_rbrSoundness` summed along a path (`sum_challengeNodesOn_friRbrError_le`). -/
theorem fri_soundness :
    (oracleVerifier (fri ω s hs d l)).soundness (.ofStateless ⟨uniformDraw (friProtocolSpec F n k l)⟩)
      (proximityLanguage ω s d δ) Set.univ
      (∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) + ENNReal.ofReal (1 - min θ δ) ^ l) :=
  soundness_of_rbrSoundness_le (fri_rbrSoundness ω s hs d l θ δ)
    (sum_challengeNodesOn_friRbrError_le ω s d l θ δ)

end fri

end Fri.Choreo
