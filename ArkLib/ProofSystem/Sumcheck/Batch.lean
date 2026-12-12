/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Batching.Claims
public import ArkLib.ProofSystem.Sumcheck.Loop
public import ArkLib.ProofSystem.Sumcheck.Sum

/-!
# Batched Sum-check over one arity

A verifier holds one Sum-check claim about each summand `S i` of a finite family, with the same
number `n` of variables left, the same grid `D` and the same degree bound `deg`. Claim `i` is a
target `tᵢ` and a statement `xᵢ` of `S i`, and it holds when `S i` sums to `tᵢ` over the grid.
Batched Sum-check checks all of them with one run of the loop:

1. The verifier draws a seed `σ` and combines the claims with the weights `a = G σ` of a
   generator `G` (`Batching.combineClaims`). The combined claim is `a ⬝ᵥ t` about the linear
   combination `∑ i, a i • S i`.
2. The Sum-check loop over `Sumcheck.Summand.sumOf S`, which reads the weights `a` from its
   statement, reduces the combined claim to a final claim with no variables left.

```
protocol
  input c
  run Batching.combineClaims G W
  run (sumOf S).sumcheck D n W
```

The final claim asserts that `∑ i, a i * (S i)(r)` is the final target, for the challenges `r` of
the loop (`Sumcheck.Summand.eval_sumOf_fixStmts_fixOracles`). Like the loop, the block does not
check the final claim.

The block is perfectly complete. Suppose `R` is a finite integral domain, and for each fixed
nonzero vector `v`, a uniform seed gives `G σ ⬝ᵥ v = 0` with probability at most `ε`. Then the
block is round-by-round sound with error `ε` at the seed and `deg / |R|` at the challenge of every
round. Over `n` rounds, its soundness error is `ε + n * deg / |R|`.

## Main definitions

* `Sumcheck.batchedSumcheckProtocolSpec`: the seed of `combineClaims`, then the `n` rounds of the
  loop.
* `Sumcheck.batchedSumcheckRbrError`: the error `ε` at the seed and `sumcheckRbrError` at the
  rounds.
* `Sumcheck.Summand.gridSum S D k`: the true value of a Sum-check claim about a member `S i`, the
  sum of its summand over the grid.
* `Sumcheck.Summand.batchedSumcheck S D G n`: the batched block.

## Main statements

* `Sumcheck.Summand.mem_claimsLanguage_gridSum`: a family of claims is true for `gridSum` exactly
  when every member claim is a true Sum-check claim about its summand.
* `Sumcheck.Summand.combinedLanguage_gridSum`: the true combined claims about the grid sums are the
  true Sum-check claims about `sumOf S`.
* `Sumcheck.Summand.batchedSumcheck_perfectlyComplete`,
  `Sumcheck.Summand.batchedSumcheck_rbrSoundness`, `Sumcheck.Summand.batchedSumcheck_soundness`,
  `Sumcheck.Summand.batchedSumcheck_rbrKnowledgeSoundness`: the security of the block.
* `Sumcheck.Summand.batchedSumcheck_rbrSoundness_of_isZeroEvading`: round-by-round soundness with
  the zero-evasion error of a zero-evading generator over a finite field.

## Implementation notes

* **One arity and one degree bound.** Every member has `n` variables left and the degree bound
  `deg`. A fixed batch of members with different numbers of variables pads them to a common arity,
  and members whose degree changes run in one loop at the largest degree with a codec per level
  (design record D21, section 6.6). Both are later steps. Handoffs between segments of rounds are
  needed only for an exit after a fixed prefix of rounds.
* **The order of the challenges.** The verifier draws the seed after the input claims are fixed
  and before the first round message. The round-by-round error at the seed is then the
  zero-evasion error of the generator, and the rounds keep the errors of `sumcheckRbrError`.
* **Prover state.** The block passes the prover's private state, of any type `W`, through both
  stages unchanged. The completeness theorem holds for every `W`.
-/

@[expose] public section

namespace Sumcheck

open scoped ENNReal NNReal ProbabilityTheory Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp CoreDefinitions ProbabilityTheory

/-! ### The protocol spec and the error -/

section Protocol

variable (R : Type) [CommSemiring R] (deg : ℕ) (Seed : Type)

/-- **The protocol spec of `batchedSumcheck`**: the challenge of `Batching.combineClaims`, the
seed `σ : Seed`, then the `n` rounds of the Sum-check loop. -/
abbrev batchedSumcheckProtocolSpec (n : ℕ) : OracleProtocolSpec :=
  PFunctor.FreeM.append (Batching.combineClaimsProtocolSpec Seed) fun _ =>
    sumcheckProtocolSpec R deg n

variable [Fintype R]

/-- **The round-by-round error of `batchedSumcheck`**: `ε` at the seed and the error
`sumcheckRbrError` of the loop, `deg / |R|` at the challenge of every round. It is noncomputable
only because the error is a real number. -/
noncomputable def batchedSumcheckRbrError (n : ℕ) (ε : ℝ≥0∞) :
    ChallengeNode oracleRoles (batchedSumcheckProtocolSpec R deg Seed n) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (Batching.combineClaimsProtocolSpec Seed)
    (fun _ => sumcheckProtocolSpec R deg n) (fun _ => ε) fun _ => sumcheckRbrError R deg n

/-- The round-by-round error of `batchedSumcheck` is at most the larger of `ε`, the error at the
seed, and `deg / |R|`, the error at the challenge of every round. -/
theorem batchedSumcheckRbrError_le (n : ℕ) (ε : ℝ≥0∞)
    (c : ChallengeNode oracleRoles (batchedSumcheckProtocolSpec R deg Seed n)) :
    batchedSumcheckRbrError R deg Seed n ε c ≤
      max ε (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  combineDraw_le oracleRoles _ _ _ _ (fun _ => le_max_left _ _)
    (fun _ c => (sumcheckRbrError_le R deg n c).trans (le_max_right _ _)) c

open PFunctor FreeM in
/-- **The error along a path of `batchedSumcheck`.** Every path meets the seed once and the
challenges of the `n` rounds once each, and the errors along it sum to at most
`ε + n * deg / |R|`. -/
theorem sum_challengeNodesOn_batchedSumcheckRbrError_le (n : ℕ) (ε : ℝ≥0∞)
    (path : Path (batchedSumcheckProtocolSpec R deg Seed n)) :
    ∑ c ∈ challengeNodesOn oracleRoles (batchedSumcheckProtocolSpec R deg Seed n) path,
        batchedSumcheckRbrError R deg Seed n ε c ≤
      ε + (n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  rw [batchedSumcheckRbrError, sum_challengeNodesOn_combineDraw]
  refine add_le_add ?_ (sum_challengeNodesOn_sumcheckRbrError_le R deg n _)
  obtain ⟨_, ⟨⟩⟩ := (Path.split _ _ path).1
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

end Protocol

namespace Summand

/-! ### Grid sums and the combined claim -/

section GridSum

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} {ℓ : Type} [Fintype ℓ]
  (S : ℓ → Summand R deg) {d : ℕ} (D : Fin d → R)

/-- **The grid sum of member `i`**, with `k` variables left: the sum
`∑ y, (S i).poly x (o i) (D ∘ y)` of its summand at the statement `x` and its component `o i` of
the oracle data over the grid `D`. A Sum-check claim about `S i` with target `t` holds exactly when
`t` is this value (`mem_claimsLanguage_gridSum`). The oracle data is that of `sumOf S`, the
members' data side by side. -/
def gridSum (k : ℕ) (i : ℓ) (x : (S i).Stmt k) (o : ((sumOf S).Oracle k).Data) : R :=
  ∑ y : Fin k → Fin d, ((S i).poly x (o i)).val.eval (D ∘ y)

/-- **A true family of claims is a family of true Sum-check claims.** A family `c` of claims with
the oracle data `o` is true for the grid sums exactly when the claim `c i` with the data `o i` is a
true Sum-check claim about `S i`, for every member `i`. -/
theorem mem_claimsLanguage_gridSum {k : ℕ} (c : (i : ℓ) → R × (S i).Stmt k)
    (o : ((sumOf S).Oracle k).Data) :
    (c, o) ∈ Batching.claimsLanguage (gridSum S D k) ↔ ∀ i, (c i, o i) ∈ (S i).language D k :=
  forall_congr' fun _ => eq_comm

/-- **The combined claim is a Sum-check claim about `sumOf S`.** A combined claim
`((t, a, x), o)` about the grid sums of the members holds exactly when the Sum-check claim
`((t, (a, x)), o)` about `sumOf S` holds. The weighted sum of the members' grid sums is the grid sum
of the weighted summand (`mem_sumOf_language`). -/
theorem combinedLanguage_gridSum (k : ℕ) :
    Batching.combinedLanguage (gridSum S D k) = (sumOf S).language D k := by
  ext ⟨⟨t, a, x⟩, o⟩
  exact eq_comm.trans (mem_sumOf_language S D t a x o).symm

end GridSum

/-! ### The batched block -/

section Batch

variable {R : Type} [CommSemiring R] [DecidableEq R] [Nontrivial R] {deg : ℕ} {ℓ : Type}
  [Fintype ℓ] (S : ℓ → Summand R deg) {d : ℕ} (D : Fin d → R) {Seed : Type}

/-- **Batched Sum-check over one arity.** On a family `c` of claims, one about each member `S i`
with `n` variables left, `Batching.combineClaims G` draws a seed `σ` and outputs the claim about
`sumOf S` with the weights `G σ` and the target `G σ ⬝ᵥ ((c i).1)ᵢ`. The Sum-check loop over
`sumOf S` and the grid `D` then reduces it to a final claim with no variables left, over the
oracles `(sumOf S).Oracle 0`. The block does not check the final claim. The prover's private state
has type `W`, which defaults to `Unit`. -/
def batchedSumcheck (G : Generator Seed ℓ R) (n : ℕ) (W : Type := Unit) :
    Choreo.OracleScript ((i : ℓ) → R × (S i).Stmt n) ((sumOf S).Oracle n)
      (R × (sumOf S).Stmt 0) ((sumOf S).Oracle 0) (batchedSumcheckProtocolSpec R deg Seed n)
      W W :=
  protocol
    input c
    run Batching.combineClaims G W
    run (sumOf S).sumcheck D n W

/-- `batchedSumcheck` is `combineClaims` bound to the Sum-check loop over `sumOf S`, by
definition. -/
theorem batchedSumcheck_eq_bind (G : Generator Seed ℓ R) (n : ℕ) (W : Type) :
    batchedSumcheck S D G n W =
      fun c => (Batching.combineClaims (B := (sumOf S).Oracle n) G W c).bind
        ((sumOf S).sumcheck D n W) :=
  rfl

/-- **Perfect completeness of `batchedSumcheck`**, for every generator and every type `W` of
prover state: from a family of true Sum-check claims, one about each member, every honest run makes
the verifier accept, and the final claim about `sumOf S` is true. It composes
`Batching.combineClaims_perfectlyComplete`, with the combined claim read as a claim about `sumOf S`
(`combinedLanguage_gridSum`), and `sumcheck_perfectlyComplete` with the invariant `⊤`. -/
theorem batchedSumcheck_perfectlyComplete (G : Generator Seed ℓ R) (n : ℕ) (W : Type) :
    Choreo.PerfectlyComplete (batchedSumcheck S D G n W)
      {q | q.1 ∈ Batching.claimsLanguage (gridSum S D n)} {q | q.1 ∈ (sumOf S).language D 0} := by
  have h₁ := Batching.combineClaims_perfectlyComplete (gridSum S D n) G W
  rw [combinedLanguage_gridSum] at h₁
  have h₂ := (sumOf S).sumcheck_perfectlyComplete D n (W := W) ⊤ IsFixInvariant.top
  rw [relation_top, relation_top] at h₂
  exact Choreo.PerfectlyComplete.bind h₁ h₂

/-- **Completeness of `batchedSumcheck`**, with error `0` for every challenge oracle `oracle`: from
a family of true Sum-check claims, one about each member, the verifier accepts and the final claim
about `sumOf S` is true (`batchedSumcheck_perfectlyComplete`). -/
theorem batchedSumcheck_completeness (G : Generator Seed ℓ R) (n : ℕ)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (batchedSumcheckProtocolSpec R deg Seed n))) :
    (Choreo.oracleReduction (batchedSumcheck S D G n)).completeness oracle
      {q | q.1 ∈ Batching.claimsLanguage (gridSum S D n)} {q | q.1 ∈ (sumOf S).language D 0} 0 :=
  (batchedSumcheck_perfectlyComplete S D G n Unit).completeness oracle

end Batch

section BatchSoundness

variable {R : Type} [CommRing R] [DecidableEq R] [IsDomain R] [Fintype R] [SampleableType R]
  {deg : ℕ} {ℓ : Type} [Fintype ℓ] (S : ℓ → Summand R deg) {d : ℕ} (D : Fin d → R)
  {Seed : Type} [SampleableType Seed]

/-- **Round-by-round soundness of `batchedSumcheck`**, with the error `batchedSumcheckRbrError`:
`ε` at the seed and `deg / |R|` at the challenge of every round (`batchedSumcheckRbrError_le`). The
hypothesis `hG` bounds by `ε` the probability that the weights `G σ` of a uniform seed have dot
product zero with a fixed nonzero vector, and `R` is a finite integral domain with uniform
challenges.
From a family with a false claim, the verifier outputs a true final claim about `sumOf S` only after
a bad challenge. It composes `Batching.combineClaims_rbrSoundness`, with the combined claim read as
a claim about `sumOf S` (`combinedLanguage_gridSum`), and `sumcheck_rbrSoundness` over `sumOf S`
with `Choreo.rbrSoundness_bind`. -/
theorem batchedSumcheck_rbrSoundness (G : Generator Seed ℓ R) (n : ℕ) {ε : ℝ≥0∞}
    (hG : ∀ v : ℓ → R, v ≠ 0 → Pr{let σ ← $ᵗ Seed}[G σ ⬝ᵥ v = 0] ≤ ε) :
    (Choreo.oracleVerifier (batchedSumcheck S D G n)).rbrSoundness
      (Batching.claimsLanguage (gridSum S D n)) ((sumOf S).language D 0)
      ⟨Choreo.uniformDraw (batchedSumcheckProtocolSpec R deg Seed n)⟩
      (batchedSumcheckRbrError R deg Seed n ε) := by
  have h₁ := Batching.combineClaims_rbrSoundness (gridSum S D n) G hG
  rw [combinedLanguage_gridSum] at h₁
  have h := Choreo.rbrSoundness_bind _ ((sumOf S).sumcheck D n) h₁
    ((sumOf S).sumcheck_rbrSoundness D n)
  rw [batchedSumcheck_eq_bind, Choreo.uniformDraw_append]
  unfold batchedSumcheckRbrError
  exact h

/-- **Soundness of `batchedSumcheck`**, with error `ε + n * deg / |R|`, under the hypotheses of
`batchedSumcheck_rbrSoundness`: on a family with a false claim, every prover makes the verifier
output a true final claim about `sumOf S` with probability at most `ε + n * deg / |R|`. The errors
of `batchedSumcheck_rbrSoundness` sum to this bound along every path
(`sum_challengeNodesOn_batchedSumcheckRbrError_le`). -/
theorem batchedSumcheck_soundness (G : Generator Seed ℓ R) (n : ℕ) {ε : ℝ≥0∞}
    (hG : ∀ v : ℓ → R, v ≠ 0 → Pr{let σ ← $ᵗ Seed}[G σ ⬝ᵥ v = 0] ≤ ε) :
    (Choreo.oracleVerifier (batchedSumcheck S D G n)).soundness
      (.ofStateless ⟨Choreo.uniformDraw (batchedSumcheckProtocolSpec R deg Seed n)⟩)
      (Batching.claimsLanguage (gridSum S D n)) ((sumOf S).language D 0)
      (ε + (n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  Choreo.soundness_of_rbrSoundness_le (batchedSumcheck_rbrSoundness S D G n hG)
    (sum_challengeNodesOn_batchedSumcheckRbrError_le R deg Seed n ε)

/-- **Round-by-round knowledge soundness of `batchedSumcheck`**, with witness `Unit` and the errors
of `batchedSumcheck_rbrSoundness`. The input relation holds at `(c, ())` when `c` is a family of
true claims, and a valid output is a true final claim about `sumOf S`. It composes the
round-by-round soundness of `combineClaims` (`Choreo.rbrKnowledgeSoundness_of_rbrSoundness`) and
`sumcheck_rbrKnowledgeSoundness` over `sumOf S` with `Choreo.rbrKnowledgeSoundness_bind`. -/
theorem batchedSumcheck_rbrKnowledgeSoundness (G : Generator Seed ℓ R) (n : ℕ) {ε : ℝ≥0∞}
    (hG : ∀ v : ℓ → R, v ≠ 0 → Pr{let σ ← $ᵗ Seed}[G σ ⬝ᵥ v = 0] ≤ ε) :
    (Choreo.oracleVerifier (batchedSumcheck S D G n)).rbrKnowledgeSoundnessOfNodes
      (fun c (_ : Unit) => c ∈ Batching.claimsLanguage (gridSum S D n))
      (fun _ _ out (_ : Unit) => out ∈ (sumOf S).language D 0)
      ⟨Choreo.uniformDraw (batchedSumcheckProtocolSpec R deg Seed n)⟩
      (batchedSumcheckRbrError R deg Seed n ε) := by
  have h₁ := Batching.combineClaims_rbrSoundness (gridSum S D n) G hG
  rw [combinedLanguage_gridSum] at h₁
  have h := Choreo.rbrKnowledgeSoundness_bind _ ((sumOf S).sumcheck D n)
    (Choreo.rbrKnowledgeSoundness_of_rbrSoundness h₁) ((sumOf S).sumcheck_rbrKnowledgeSoundness D n)
  rw [batchedSumcheck_eq_bind, Choreo.uniformDraw_append]
  unfold batchedSumcheckRbrError
  exact h

end BatchSoundness

section ZeroEvading

variable {R : Type} [Field R] [DecidableEq R] [Fintype R] [SampleableType R] {deg : ℕ} {ℓ : Type}
  [Fintype ℓ] (S : ℓ → Summand R deg) {d : ℕ} (D : Fin d → R) {Seed : Type}
  [SampleableType Seed]

/-- **Round-by-round soundness of `batchedSumcheck` with a zero-evading generator**, over a finite
field: the error at the seed is the zero-evasion error `ε` of `G`
(`CoreDefinitions.IsZeroEvadingGenerator.prob_le`), and `deg / |R|` at every round. -/
theorem batchedSumcheck_rbrSoundness_of_isZeroEvading (G : Generator Seed ℓ R) (n : ℕ)
    {ε : unitInterval} (hG : IsZeroEvadingGenerator G ε) :
    (Choreo.oracleVerifier (batchedSumcheck S D G n)).rbrSoundness
      (Batching.claimsLanguage (gridSum S D n)) ((sumOf S).language D 0)
      ⟨Choreo.uniformDraw (batchedSumcheckProtocolSpec R deg Seed n)⟩
      (batchedSumcheckRbrError R deg Seed n (ENNReal.ofReal ε)) :=
  batchedSumcheck_rbrSoundness S D G n hG.prob_le

end ZeroEvading

end Summand

end Sumcheck
