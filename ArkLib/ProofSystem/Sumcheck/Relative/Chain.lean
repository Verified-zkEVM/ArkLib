/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Round
public import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness
public import ArkLib.Interactive.Security.Composition.ChainCompleteness
public import ArkLib.Interactive.Security.Implications.RoundByRound

/-!
# The `k`-round relative Sum-check over a summand

`S.chain D k` reduces a claim about the summand `S` with `k` variables left to a claim with none.
It runs `k` copies of `S.round D`, from `k` variables down to `0`, and each draws its challenge
uniformly with `$ᵗ R` (`draw`). It is built with `StageChain.Composed.iterateDownFree` from one
`consFree` segment per round (`roundSegment`). The chain does not check its final claim. The
final claim `((t, x), o)` holds when the constant summand `S.poly x o` is `t`
(`mem_language_zero`). A downstream verifier can check it when it can compute that constant from
queries to the final oracles, as for `oracleSummand` with one query.

The honest provers `S.provers D inv k` carry a private state of any type `W` through the rounds
unchanged. The invariant `inv` of the statement, the oracle data and the prover state appears only
in their relations. `provers_complete` and `chain_completeness` take a proof
`hinv : S.IsFixInvariant inv` that fixing a variable keeps `inv`, and go from `S.relation D inv k`
to `S.relation D inv 0`. A protocol that runs the chain between its own stages uses this to bring
its witness, and facts that relate the witness to the oracles, to the stage after the chain. A
caller with no prover state uses `inv := ⊤` and `IsFixInvariant.top`.

Security follows from the one-round theorems by composition.
`StageChain.Provers.iterateDown_complete` composes `round_completeness` into the certificate
`provers_complete`, which `StageChain.Provers.completeness` turns into `chain_completeness` and
which `StageChain.Provers.complete_append` takes when the chain is appended to other stages.
`StageChain.RbrSoundnessStages.composed` composes `round_rbrSoundness`. Since every path of the
chain meets `k` challenges, `OracleVerifier.soundness_of_rbrSoundness_uniform` turns the bound
`deg / |R|` at each challenge into soundness with error `k * deg / |R|`. Every bound holds for
every summand.

## Main definitions

* `Sumcheck.Relative.Summand.chain`: the `k`-round protocol.
* `Sumcheck.Relative.Summand.provers`, `Sumcheck.Relative.Summand.rbrStages`: its honest provers
  and its round-by-round soundness certificate, one stage per round.
* `Sumcheck.Relative.Summand.chainChallenges`: the challenges of a view of the chain, in draw
  order.

## Main results

* `Sumcheck.Relative.Summand.outputData_chain`, `Sumcheck.Relative.Summand.out_chain_snd`,
  `Sumcheck.Relative.Summand.output_chain_of_verifyWith_eq_some`: the output of the chain. On every
  view with the challenges `r`, also a rejected one, the output oracle data is `S.fixOracles r` of
  the input data and the public part of the candidate output statement is `S.fixStmts r` of the
  input statement. Every statement the verifier accepts is this candidate.
* `Sumcheck.Relative.Summand.provers_complete`, `Sumcheck.Relative.Summand.chain_completeness`:
  the chain is perfectly complete, for every type of prover state and every invariant `inv` with
  `S.IsFixInvariant inv`.
* `Sumcheck.Relative.Summand.chain_rbrSoundness`, `Sumcheck.Relative.Summand.rbrStages_error_le`:
  the chain is round-by-round sound with error at most `deg / |R|` at every challenge.
* `Sumcheck.Relative.Summand.chain_soundness`: the chain is sound with error `k * deg / |R|`.

## Implementation notes

* **Recursion on the number of remaining variables.** The chain is indexed by the number `k` of
  variables left, and `S.chain D (k + 1)` is `S.round D k` in front of `S.chain D k` by definition.
  The `Fin`-indexed `StageChain.Composed.iterate` would index the round for `i : Fin (n + 1)` by
  `n - i` variables left and need casts between `n - i.succ + 1` and `n - i` at every round. The
  count-down iterators `StageChain.Composed.iterateDownFree`, `StageChain.Provers.iterateDown` and
  `StageChain.RbrSoundnessStages.iterateDown` need none.
* **`consFree` and query cost.** The output oracles of a round depend only on its challenge
  (`outputMap_round`). `StageChain.Composed.consFree` uses this to compose the output maps of the
  rounds directly (`OracleVerifier.appendOutputMap`), and the chain it builds is `Free`, which
  `StageChain.Composed.iterateDownFree` needs of every tail. Since each round sends its polynomial
  in the clear, the chain has no round-message oracles. A query to the final oracles of
  `S.chain D k` runs as the queries of `S.fixOracle r₁`, …, `S.fixOracle r_k` to the input
  oracles. For `oracleSummand` it is one query to the input polynomial, at `(r₁, …, r_k)`.
  `StageChain.Composed.cons` would make the same queries: the accepted-statement program of a
  round (the `outQ` of `Choreo.oracleAccepts`) reads `g(r)` from the public message and queries no
  oracle. It would still recompute the output statement of every earlier round on each query, and
  it gives no `Free` evidence for the chain.
* **Uniform challenges.** The chain draws every challenge with `$ᵗ R` (`draw`), which is what the
  soundness bound needs. Completeness holds for every stateless challenge implementation, but
  `chain` still needs `SampleableType R` to store `draw` in each stage.
-/

@[expose] public section

namespace Sumcheck.Relative.Summand

open scoped ENNReal NNReal
open CPoly CompPoly Interactive Interaction OracleComp

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} (S : Summand R deg)
  {d : ℕ} (D : Fin d → R)

section Chain

variable [Nontrivial R] [SampleableType R]

/-- **One round as a chain segment**: `S.round D k` in front of a `Free` chain `t` from `k`
variables left, with the challenge drawn by `draw`. Since the output oracles of the round do not
depend on the claim (`outputMap_round`), the round is a `consFree` stage and the result is again
`Free`. `chain` iterates this segment. -/
def roundSegment (k : ℕ)
    (t : StageChain.Composed (R × S.Stmt k) (S.Oracle k) (R × S.Stmt 0) (S.Oracle 0))
    (ht : t.Free) :
    (c : StageChain.Composed (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt 0)
      (S.Oracle 0)) × c.Free :=
  StageChain.Composed.consFreeSeg (roundProtocol R deg)
    (Choreo.oracleVerifier (S.round D k)) (draw R deg)
    (Choreo.oracleAccepts (S.round D k)) (S.roundOutputMap k)
    (S.outputMap_round D k) t ht

/-- **The `k`-round relative Sum-check over the summand `S`**, from claims with `k` variables left
to claims with none: `k` copies of `S.round D`, each drawing its challenge with `$ᵗ R`.
`S.chain D (k + 1)` is `S.round D k` in front of `S.chain D k`, with no casts between the
rounds. -/
def chain (k : ℕ) :
    StageChain.Composed (R × S.Stmt k) (S.Oracle k) (R × S.Stmt 0) (S.Oracle 0) :=
  (StageChain.Composed.iterateDownFree (StmtIn := fun k => R × S.Stmt k) (B := S.Oracle)
    (S.roundSegment D) (.nil _) (StageChain.Composed.nil_free _) k).1

/-! ### The output of the chain -/

/-- **The challenges of a run of `chain`, in draw order.** On a view of `S.chain D k`, entry `i` is
the challenge of the round that runs with `k - i` variables left: entry `0` is the first challenge
drawn. The view of each round is `⟨g, r, ⟨⟩⟩`, and the function reads `r` from it. -/
def chainChallenges : (k : ℕ) → ViewTranscript (S.chain D k).chain.protocol → Fin k → R
  | 0, _ => Fin.elim0
  | k + 1, v =>
    Fin.cons (Generic.Transcript.split (roundProtocol R deg)
        (fun _ => (S.chain D k).chain.protocol) v).1.2.1
      (chainChallenges k (Generic.Transcript.split (roundProtocol R deg)
        (fun _ => (S.chain D k).chain.protocol) v).2)

/-- The composed output map that `iterateDownFree` returns with `S.chain D k` sends the input
oracle data to `S.fixOracles` of the challenges. `outputData_chain` states it for the output map
of the chain's verifier. -/
private theorem outputData_chainFree (k : ℕ) (v : ViewTranscript (S.chain D k).chain.protocol)
    (data : (pathBundle (S.Oracle k) (S.chain D k).chain.protocol v.path).Data) :
    ((StageChain.Composed.iterateDownFree (StmtIn := fun k => R × S.Stmt k) (B := S.Oracle)
      (S.roundSegment D) (.nil _) (StageChain.Composed.nil_free _) k).2.map v).f data =
      (S.fixOracles (S.chainChallenges D k v)).f data.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine (ih _ _).trans (congrArg (S.fixOracles _).f ?_)
    exact S.roundOutputMap_f k
      (Generic.Transcript.split (roundProtocol R deg) (fun _ => (S.chain D k).chain.protocol) v).1
      ((OracleVerifier.splitPathBundle (inputOracles := S.Oracle (k + 1)) v).f data).1

/-- **The output oracles of the chain.** On every view `v` and every input statement, the output
map of the verifier of `S.chain D k` sends the input oracle data `data.1` to
`(S.fixOracles r).f data.1`, where `r = S.chainChallenges D k v` lists the challenges in draw
order. The equation holds also on views that the verifier rejects. `OracleVerifier.run` pairs
this data with the statement that `verifyWith` accepts (`output_chain_of_verifyWith_eq_some`). The
proof is an induction on `k` through `StageChain.Composed.iterateDownFree`, with the output oracle
data of one round (`roundOutputMap_f`). -/
theorem outputData_chain (k : ℕ) (stmt : R × S.Stmt k)
    (v : ViewTranscript (S.chain D k).chain.protocol)
    (data : (pathBundle (S.Oracle k) (S.chain D k).chain.protocol v.path).Data) :
    ((S.chain D k).verifier.outputMap stmt v).f data =
      (S.fixOracles (S.chainChallenges D k v)).f data.1 :=
  (congrArg (fun m => (m v).f data)
    ((StageChain.Composed.iterateDownFree (StmtIn := fun k => R × S.Stmt k) (B := S.Oracle)
      (S.roundSegment D) (.nil _) (StageChain.Composed.nil_free _) k).2.eq stmt)).trans
    (S.outputData_chainFree D k v data)

/-- **The candidate output statement of the chain.** `StageChain.Composed.out` is the total
candidate output of the verifier of `S.chain D k`: it is defined on every view, also on views the
verifier rejects, and every statement the verifier accepts equals it (`accepts.accepted`). On every
view `v`, its public part from `(t, x)` is `S.fixStmts r x`, where `r = S.chainChallenges D k v`
lists the challenges in draw order. Each round's candidate output holds `S.fixStmt r` of its input
statement (`eval_round`), and the proof unfolds these by induction on `k`. -/
theorem out_chain_snd (k : ℕ) (stmt : R × S.Stmt k)
    (v : ViewTranscript (S.chain D k).chain.protocol)
    (data : (pathBundle (S.Oracle k) (S.chain D k).chain.protocol v.path).Data) :
    ((S.chain D k).out stmt v data).2 = S.fixStmts (S.chainChallenges D k v) stmt.2 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (ih _ _ _).trans rfl

/-- **The output of an accepted run of the chain.** If the verifier of `S.chain D k` accepts the
claim `stmt` with oracle data `data` on the view `v` and outputs `out`, the run returns the output
statement `out = (out.1, S.fixStmts r stmt.2)` and the output oracle data
`(S.fixOracles r).f data.1`, where `r = S.chainChallenges D k v` lists the challenges in draw
order. This pair is the `some` verdict of `OracleVerifier.run` on a transcript with
view `v` and path data `data`, since its decision is `verifyWith` on that view and data. A run
through `OracleVerifier.executeWith` returns this pair only when its `decision` callback returns
`verifyWith stmt v data` on the same view and data. -/
theorem output_chain_of_verifyWith_eq_some {k : ℕ} {stmt : R × S.Stmt k}
    {v : ViewTranscript (S.chain D k).chain.protocol}
    {data : (pathBundle (S.Oracle k) (S.chain D k).chain.protocol v.path).Data}
    {out : R × S.Stmt 0} (h : (S.chain D k).verifier.verifyWith stmt v data = some out) :
    ((out, ((S.chain D k).verifier.outputMap stmt v).f data) :
        OracleVerifier.Output (R × S.Stmt 0) (S.Oracle 0)) =
      ((out.1, S.fixStmts (S.chainChallenges D k v) stmt.2),
        (S.fixOracles (S.chainChallenges D k v)).f data.1) := by
  rw [S.outputData_chain D k stmt v data]
  refine congrArg (·, _) (Prod.ext rfl ?_)
  rw [(S.chain D k).accepts.accepted stmt v data out h]
  exact S.out_chain_snd D k stmt v data

/-- **The honest provers of `chain`**, with a private state of type `W`: the stage of
`S.chain D k` that runs `S.round D i` gets the prover of `S.round D i W`, for `i` from `k - 1` down
to `0`, and each hands on the prover state unchanged. `S.chain D 0` has no stages and no prover
moves. The provers start from the relation `S.relation D inv k` and end at `S.relation D inv 0`.
The invariant `inv` appears only in these relations: the provers are the same for every `inv`. The
chain prover is `(S.provers D inv k).prover`, and it runs when the round provers do. -/
def provers {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (k : ℕ) :
    StageChain.Provers (S.relation D inv 0) (S.chain D k).chain W (S.relation D inv k) :=
  StageChain.Provers.iterateDown (c := fun k => (S.chain D k).chain) (W := fun _ => W)
    (R := S.relation D inv)
    (fun k Ps => .cons _ (Choreo.oracleProver (S.round D k W)) fun _ => Ps) .nil k

/-- **The honest provers of `chain` are complete with error `0`**, for every invariant `inv` that
fixing a variable keeps. Every stage is complete for every stateless challenge implementation by
`round_completeness`, and `StageChain.Provers.iterateDown_complete` composes the stages. A protocol
that appends `chain` to other stages with `StageChain.Provers.append` passes this to
`StageChain.Provers.complete_append`. -/
theorem provers_complete {W : Type} {inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop}
    (hinv : S.IsFixInvariant inv) (k : ℕ) : (S.provers D inv k).Complete 0 :=
  (StageChain.Provers.iterateDown_complete (e := 0) (ε := 0) _ _
    (fun k _ _ hPs => by
      exact StageChain.Provers.complete_cons _ _ _
        (fun challenges => S.round_completeness D k inv hinv (.ofStateless challenges))
        fun _ => hPs)
    (by exact trivial) k).mono (by simp)

/-- **Perfect completeness of the chain**, for every stateless challenge implementation
(`.ofStateless challenges`) and every invariant `inv` that fixing a variable keeps: from a true
claim with `k` variables left and a prover state `w` that satisfies `inv`, the honest provers make
the chain verifier accept, the final claim is true, and the provers hand on the same `w`, which
satisfies `inv` for the final claim. This is `provers_complete` composed by
`StageChain.Provers.completeness`. The theorem needs `SampleableType R` only because `chain`
stores the uniform sampler `draw` in each stage; the completeness experiment draws challenges
from `challenges`. -/
theorem chain_completeness {W : Type} {inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop}
    (hinv : S.IsFixInvariant inv) (k : ℕ)
    (challenges : QueryImpl (challengeSpec oracleRoles (S.chain D k).chain.protocol) ProbComp) :
    ((S.provers D inv k).reduction (S.chain D k).compatibility).completeness
      (.ofStateless challenges) (S.relation D inv k) (S.relation D inv 0) 0 :=
  (S.provers D inv k).completeness _ (S.provers_complete D hinv k) challenges

/-- Every path of `S.chain D k` meets at most `k` challenges, one per round. This is the count
that `OracleVerifier.soundness_of_rbrSoundness_uniform` needs for `chain_soundness`. -/
theorem card_challengeNodesOn_chain (k : ℕ)
    (path : PFunctor.FreeM.Path (S.chain D k).chain.protocol) :
    (challengeNodesOn oracleRoles (S.chain D k).chain.protocol path).card ≤ k := by
  simpa using card_challengeNodesOn_countdown_le (fun k => (S.chain D k).chain.protocol)
    (fun _ => roundProtocol R deg) (fun _ => rfl) (fun _ => 1) 0
    (fun _ path => by
      rcases path with ⟨g, r, ⟨⟩⟩
      rw [card_challengeNodesOn_sender rfl, card_challengeNodesOn_receiver rfl,
        challengeNodesOn_pure, Finset.card_empty])
    (fun _ => Nat.le_of_eq rfl) k path

end Chain

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **The round-by-round soundness certificate of `chain`**: `round_rbrSoundness` at every stage,
with error `deg / |R|`. It is noncomputable only because the error is a real number. -/
noncomputable def rbrStages (k : ℕ) :
    StageChain.RbrSoundnessStages (S.language D 0) (S.chain D k).chain (S.language D k) :=
  StageChain.RbrSoundnessStages.iterateDown (c := fun k => (S.chain D k).chain)
    (L := S.language D)
    (fun k T => .cons _ (Choreo.oracleAccepts (S.round D k)) _ (S.round_rbrSoundness D k)
      fun _ => T) .nil k

/-- **Round-by-round soundness of the chain**, with error `(S.rbrStages D k).error`, which is at
most `deg / |R|` at every challenge (`rbrStages_error_le`). -/
theorem chain_rbrSoundness (k : ℕ) :
    (S.chain D k).verifier.rbrSoundness (S.language D k) (S.language D 0)
      ⟨(S.chain D k).chain.draw⟩ (S.rbrStages D k).error :=
  (S.rbrStages D k).composed (S.chain D k)

/-- The round-by-round soundness error of the chain is at most `deg / |R|` at every challenge,
because every stage's error is. The bound is the one-round bound of `round_rbrSoundness`, which
assumes a finite integral domain and uniform challenges. -/
theorem rbrStages_error_le (k : ℕ)
    (ch : ChallengeNode oracleRoles (S.chain D k).chain.protocol) :
    (S.rbrStages D k).error ch ≤ (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  have h : (S.rbrStages D k).StageErrorsLE (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
    StageChain.RbrSoundnessStages.iterateDown_errorsLE _ _
      (fun _ _ hT => by exact ⟨fun _ => le_rfl, fun _ => hT⟩) (by exact trivial) k
  exact (S.rbrStages D k).error_le h ch

/-- **Soundness of the chain**, with error `k * deg / |R|`, when `R` is a finite integral domain
and the chain draws its challenges uniformly (`draw`). Let the input claim be false, with `k`
variables left. Then every prover makes the chain verifier output a true final claim with
probability at most `k * deg / |R|`. This follows from `chain_rbrSoundness`,
`rbrStages_error_le` and `card_challengeNodesOn_chain`. -/
theorem chain_soundness (k : ℕ) :
    (S.chain D k).verifier.soundness (.ofStateless ⟨(S.chain D k).chain.draw⟩)
      (S.language D k) (S.language D 0)
      ((k : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  simpa only [nsmul_eq_mul] using OracleVerifier.soundness_of_rbrSoundness_uniform
    (S.chain_rbrSoundness D k) (S.rbrStages_error_le D k) (S.card_challengeNodesOn_chain D k)

end Soundness

end Sumcheck.Relative.Summand
