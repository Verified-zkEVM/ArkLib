/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Chain
public import ArkLib.Data.MvPolynomial.Multilinear

/-!
# The zero-check reduction over relative Sum-check

A zero-check proves that a summand `G` vanishes on the Boolean cube `{0, 1}^k`. It is one
challenge round in front of the Sum-check chain over the weighted summand `G.eqWeighted`:

* **The zero-check round** (`G.zeroCheckRound k`). On the claim `(g, o)` about `G`, the verifier
  sends a point `τ : Fin k → R`, drawn uniformly (`zeroCheckDraw`). The round outputs the claim
  `((0, (g, 1, τ)), o)` about `G.eqWeighted`, which states `∑ y ∈ {0, 1}^k, eq(τ, y) G(y) = 0`
  (`mem_eqWeighted_language`). The oracles pass through unchanged: the round adds no oracle and
  makes no query, and the prover sends nothing.
* **Sum-check** (`G.eqWeighted.chain ![0, 1] k`) then reduces this claim to a claim with no
  variables left.

Written in the `protocol` notation, the zero-check round reads

```
-- G.zeroCheckRound k
protocol
  input g, oracles o
  verifier sends challenge τ : Fin k → R
  output ((0 : R), (g, (1 : R), τ)), oracles o
```

`G.zeroCheckChain k` puts the round in front of the chain with `StageChain.Composed.cons`. Its
input language `G.zeroCheckLanguage k` holds the claims `(g, o)` such that `G.poly g o` is zero at
every point `![0, 1] ∘ y` of the cube. Its output language is the chain's final language
`G.eqWeighted.language ![0, 1] 0`, as for `chain`.

## Security

**Completeness.** If `G` vanishes on the cube, every term of `∑ y, eq(τ, y) G(y)` is zero, and the
target `0` is correct for every `τ`. The round is therefore perfectly complete for every challenge
oracle (`zeroCheckRound_completeness`), and the chain is by `chain_completeness` with the invariant
of `IsFixInvariant.eqWeighted`. `StageChain.Provers.complete_cons` composes the two.

**Soundness.** Let `G` be nonzero at some point of the cube, and let `v y = G(![0, 1] ∘ y)` be its
values there. The sum `∑ y, eq(τ, y) G(y)` is the multilinear extension `MLE v` evaluated at `τ`
(`MvPolynomial.MLE_eval`). This polynomial is nonzero (`MvPolynomial.MLE_eq_zero_iff`) and has
degree at most `1` in each of its `k` variables (`MvPolynomial.MLE_degreeOf`). By the
Schwartz–Zippel lemma (`Probability.prob_polynomial_identity_le`) a uniform `τ` makes it zero with
probability at most `k / |R|` (`prob_mem_eqWeighted_language_le`), when `R` is a finite integral
domain. This is the round's error (`zeroCheckRound_rbrSoundness`). Otherwise the Sum-check claim
with target `0` is false, and the chain's round-by-round soundness applies (`chain_rbrSoundness`).
`StageChain.RbrSoundnessStages.cons` composes the round with the chain's certificate `rbrStages`
(`zeroCheckRbrStages`). Along every path the errors sum to the round's `k / |R|` plus at most `k`
errors of the chain, each at most `(degG + 1) / |R|` (`rbrStages_error_le`,
`card_challengeNodesOn_chain` and `sum_challengeNodesOn_combineDraw`). The soundness error is
therefore `k / |R| + k · (degG + 1) / |R|` (`zeroCheckChain_soundness`).

## Main definitions

* `Sumcheck.Relative.zeroCheckProtocol`, `Sumcheck.Relative.zeroCheckDraw`: the shape of the
  zero-check round, one challenge `τ : Fin k → R`, and its uniform sampler.
* `Sumcheck.Relative.Summand.zeroCheckRound`: the zero-check round as a `Choreo` script.
* `Sumcheck.Relative.Summand.zeroCheckLanguage`, `Sumcheck.Relative.Summand.zeroCheckRelation`:
  the claims that `G` vanishes on the cube, and those claims together with a prover state that
  satisfies an invariant.
* `Sumcheck.Relative.Summand.zeroCheckChain`: the zero-check round followed by Sum-check over
  `G.eqWeighted`.
* `Sumcheck.Relative.Summand.zeroCheckProvers`, `Sumcheck.Relative.Summand.zeroCheckRbrStages`:
  its honest provers and its round-by-round soundness certificate.
* `Sumcheck.Relative.Summand.zeroCheckPoint`, `Sumcheck.Relative.Summand.zeroCheckChallenges`:
  the point `τ` and the Sum-check challenges of a view of the chain.

## Main results

* `Sumcheck.Relative.Summand.zeroCheckRound_completeness`,
  `Sumcheck.Relative.Summand.zeroCheckChain_completeness`: the round and the chain are perfectly
  complete.
* `Sumcheck.Relative.Summand.prob_mem_eqWeighted_language_le`: the Schwartz–Zippel bound
  `k / |R|` of the round.
* `Sumcheck.Relative.Summand.zeroCheckRound_rbrSoundness`,
  `Sumcheck.Relative.Summand.zeroCheckChain_rbrSoundness`: round-by-round soundness of the round,
  with error `k / |R|`, and of the chain.
* `Sumcheck.Relative.Summand.zeroCheckChain_soundness`: the chain is sound with error
  `k / |R| + k · (degG + 1) / |R|`.
* `Sumcheck.Relative.Summand.outputData_zeroCheckChain`,
  `Sumcheck.Relative.Summand.out_zeroCheckChain_snd`,
  `Sumcheck.Relative.Summand.output_zeroCheckChain_of_verifyWith_eq_some`: the output of the
  chain. On every view with the point `τ` and the Sum-check challenges `r`, also a rejected one,
  the output oracle data is `G.fixOracles r` of the input data, and the candidate output statement
  has the statement `G.fixStmts r g` and the scalar `eq(τ, r)`. Every statement the verifier
  accepts is this candidate.

## Implementation notes

* **The grid.** The chain runs Sum-check over the grid `![0, 1]`, on which the Boolean weight of
  `eqWeighted` interpolates (`Summand.eqWeighted`). The input language reads `G` at the points
  `![0, 1] ∘ y` of the same grid, and the multilinear extension of `MvPolynomial.MLE` reads them
  at `fun i => (y i : R)`. The two agree because `![0, 1] b = (b : R)` for `b : Fin 2`.
* **`cons` and query cost.** The output oracles of the zero-check round are its input oracles.
  `StageChain.Composed.cons` composes the round with the chain through the round's acceptance
  certificate `Choreo.oracleAccepts`, which makes no query. A query to the final oracles of the
  zero-check chain therefore makes the queries of the Sum-check chain and no more.
-/

@[expose] public section

namespace Sumcheck.Relative

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp

section Protocol

variable (R : Type) (k : ℕ)

/-- **The shape of the zero-check round**: the verifier sends one challenge, a point
`τ : Fin k → R`. The prover sends nothing. -/
abbrev zeroCheckProtocol : OracleProtocol :=
  OracleProtocol.challenge (Fin k → R) OracleProtocol.done

/-- The uniform sampler of `zeroCheckProtocol`: the point `τ` is drawn with `$ᵗ (Fin k → R)`. -/
def zeroCheckDraw [SampleableType R] :
    (c : ChallengeNode oracleRoles (zeroCheckProtocol R k)) →
      ProbComp (challengeSpec oracleRoles (zeroCheckProtocol R k) c)
  | ⟨.inl _, _⟩ => $ᵗ (Fin k → R)
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

end Protocol

namespace Summand

variable {R : Type} [CommRing R] [DecidableEq R] {degG : ℕ} (G : Summand R degG)

/-! ### The round and its languages -/

/-- **The zero-check round** over the summand `G`, as a `Choreo` script on the claim `g` with
`k` variables left and input oracles `o`. The verifier sends a point `τ : Fin k → R`, and the
round outputs the claim `((0, (g, 1, τ)), o)` about `G.eqWeighted`: the target `0`, the statement
`g` of `G`, the scalar `1` and the point `τ`. The oracles pass through unchanged, and the prover
sends nothing. The prover's private state has type `W`, which defaults to `Unit`, and the prover
hands it on unchanged. The verifier does not depend on `W`
(`oracleVerifier_zeroCheckRound`). -/
def zeroCheckRound (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (G.Stmt k) (G.Oracle k) (R × G.eqWeighted.Stmt k)
      (G.eqWeighted.Oracle k) (zeroCheckProtocol R k) W W :=
  protocol
    input g, oracles o
    verifier sends challenge τ : Fin k → R
    output ((0 : R), (g, (1 : R), τ)), oracles o

/-- On the challenge `τ`, the zero-check round makes no checks and outputs the claim
`((0, (g, 1, τ)), o)`. -/
@[simp]
theorem eval_zeroCheckRound (k : ℕ) (W : Type) (g : G.Stmt k) (o : (G.Oracle k).Data)
    (τ : Fin k → R) :
    (G.zeroCheckRound k W g).eval o ⟨τ, ⟨⟩⟩ = ([], ((0 : R), (g, (1 : R), τ)), o) :=
  rfl

/-- **The verifier of the zero-check round does not depend on the prover state.** The script of
`G.zeroCheckRound k W` differs from that of `G.zeroCheckRound k`, where `W := Unit`, only in the
prover's private state, which the verifier never reads. `zeroCheckChain` stores the verifier of
`G.zeroCheckRound k`, and the prover of `G.zeroCheckRound k W` runs against it. -/
theorem oracleVerifier_zeroCheckRound (k : ℕ) (W : Type) :
    Choreo.oracleVerifier (G.zeroCheckRound k W) = Choreo.oracleVerifier (G.zeroCheckRound k) :=
  rfl

/-- **The claims that `G` vanishes on the cube**: the statements `g` and oracle data `o` such
that `G.poly g o` is zero at every point `![0, 1] ∘ y` of `{0, 1}^k`, for `y : Fin k → Fin 2`. -/
def zeroCheckLanguage (k : ℕ) : Set (G.Stmt k × (G.Oracle k).Data) :=
  {q | ∀ y : Fin k → Fin 2, (G.poly q.1 q.2).val.eval ((![0, 1] : Fin 2 → R) ∘ y) = 0}

omit [DecidableEq R] in
/-- The entries of the grid `![0, 1]` are the casts of the points of `Fin 2`, the points of the cube
that `MvPolynomial.MLE` reads. -/
private theorem boolean_apply (b : Fin 2) : (![0, 1] : Fin 2 → R) b = ((b : ℕ) : R) := by
  fin_cases b <;> simp

/-- **The claims that `G` vanishes on the cube, together with a prover state that satisfies
`inv`**: the pairs `((g, o), w)` with `(g, o) ∈ G.zeroCheckLanguage k` and `inv k g o w`. The
invariant is that of `G`, as in `Summand.relation`. -/
def zeroCheckRelation {W : Type} (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop)
    (k : ℕ) : Set ((G.Stmt k × (G.Oracle k).Data) × W) :=
  {q | q.1 ∈ G.zeroCheckLanguage k ∧ inv k q.1.1 q.1.2 q.2}

/-- **Perfect completeness of the zero-check round**, for every challenge oracle `oracle` and every
invariant `inv` of `G`: from a claim that `G` vanishes on the cube and a prover state `w` that
satisfies `inv`, the verifier accepts, the output claim `((0, (g, 1, τ)), o)` about `G.eqWeighted`
is true, and the prover hands on `w`. Every term of `∑ y, eq(τ, y) G(y)` is zero, and the target
`0` is therefore correct for every `τ` (`mem_eqWeighted_language`). -/
theorem zeroCheckRound_completeness (k : ℕ) {W : Type}
    (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (zeroCheckProtocol R k))) :
    (Choreo.oracleReduction (G.zeroCheckRound k W)).completeness oracle
      (G.zeroCheckRelation inv k)
      (G.eqWeighted.relation ![0, 1] (fun k x o w => inv k x.1 o w) k) 0 := by
  refine Choreo.oracleReduction_completeness_of_jointRun _ _ _ ?_ oracle
  rintro ⟨g, o⟩ w ⟨hzero, hw⟩ obs hobs
  simp only [Choreo.jointRun, zeroCheckRound, Choreo.withInputOracles,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, pure_bind, simulateQ_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨τ, -, rfl⟩ := hobs
  refine ⟨rfl, ?_, hw⟩
  refine (G.mem_eqWeighted_language ![0, 1] 0 g 1 τ o).mpr ?_
  rw [one_mul]
  exact Finset.sum_eq_zero fun y _ => by
    rw [show (G.poly g o).val.eval ((![0, 1] : Fin 2 → R) ∘ y) = 0 from hzero y, mul_zero]

/-! ### The bad event of the round -/

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **The Schwartz–Zippel bound of the zero-check round.** If `G.poly g o` is nonzero at some point
of the cube, a uniform `τ : Fin k → R` makes the claim `((0, (g, 1, τ)), o)` about `G.eqWeighted`
true with probability at most `k / |R|`. The claim states that the multilinear extension of the
values of `G` on the cube vanishes at `τ` (`MvPolynomial.MLE_eval`). This extension is a nonzero
polynomial (`MvPolynomial.MLE_eq_zero_iff`) with degree at most `1` in each of its `k` variables
(`MvPolynomial.MLE_degreeOf`), and `Probability.prob_polynomial_identity_le` bounds the
probability that it vanishes. -/
theorem prob_mem_eqWeighted_language_le {k : ℕ} (g : G.Stmt k) (o : (G.Oracle k).Data)
    (h : (g, o) ∉ G.zeroCheckLanguage k) :
    Pr{let τ ← $ᵗ (Fin k → R)}[((0, (g, 1, τ)), o) ∈ G.eqWeighted.language ![0, 1] k] ≤
      (((k : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  classical
  let v : (Fin k → Fin 2) → R := fun y => (G.poly g o).val.eval ((![0, 1] : Fin 2 → R) ∘ y)
  have hv : MvPolynomial.MLE v ≠ 0 := fun h0 =>
    h fun y => (MvPolynomial.MLE_eq_zero_iff v).mp h0 y
  have hmem : ∀ τ : Fin k → R, ((0, (g, 1, τ)), o) ∈ G.eqWeighted.language ![0, 1] k →
      MvPolynomial.eval τ (MvPolynomial.MLE v) = 0 := fun τ hτ => by
    rw [G.mem_eqWeighted_language, one_mul] at hτ
    rw [MvPolynomial.MLE_eval, ← hτ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [MvPolynomial.eqTilde_eq_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [boolean_apply]
    ring
  refine (prEvent_mono _ _ _ hmem).trans ?_
  refine (Probability.prob_polynomial_identity_le (d := 2) _ hv fun i =>
    (MvPolynomial.MLE_degreeOf v i).trans_lt one_lt_two).trans_eq ?_
  rw [ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast, Nat.add_one_sub_one,
    mul_one]

/-- **Round-by-round soundness of the zero-check round**, with error `k / |R|` at its challenge,
when `R` is a finite integral domain and `τ` is drawn uniformly (`zeroCheckDraw`). From a claim
that `G` does not vanish on the cube, the output claim about `G.eqWeighted` is true with
probability at most `k / |R|` (`prob_mem_eqWeighted_language_le`). -/
theorem zeroCheckRound_rbrSoundness (k : ℕ) :
    (Choreo.oracleVerifier (G.zeroCheckRound k)).rbrSoundness (G.zeroCheckLanguage k)
      (G.eqWeighted.language ![0, 1] k) ⟨zeroCheckDraw R k⟩
      (fun _ => (((k : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun ⟨g, o⟩ hfalse => ?_
  refine .oracleChallenge (fun τ => ((0, (g, 1, τ)), o) ∈ G.eqWeighted.language ![0, 1] k)
    (fun _ => G.prob_mem_eqWeighted_language_le g o hfalse) fun τ => .done fun hbad hacc => hbad ?_
  rw [Choreo.oracleVerifier_validAcceptance_iff, eval_zeroCheckRound] at hacc
  exact hacc.2

end Soundness

/-! ### The chain -/

section Chain

variable [Nontrivial R] [SampleableType R]

/-- **The zero-check reduction**: the zero-check round `G.zeroCheckRound k`, with `τ` drawn by
`zeroCheckDraw`, then Sum-check over `G.eqWeighted` on the grid `![0, 1]`
(`G.eqWeighted.chain ![0, 1] k`). It starts from a claim `(g, o)` about `G` with `k` variables
left and ends with the final claim of Sum-check, about `G.eqWeighted` with no variables left. Like
`chain`, it does not check its final claim. -/
def zeroCheckChain (k : ℕ) :
    StageChain.Composed (G.Stmt k) (G.Oracle k) (R × G.eqWeighted.Stmt 0)
      (G.eqWeighted.Oracle 0) :=
  .cons (zeroCheckProtocol R k) (Choreo.oracleVerifier (G.zeroCheckRound k)) (zeroCheckDraw R k)
    (Choreo.oracleAccepts (G.zeroCheckRound k)) fun _ => G.eqWeighted.chain ![0, 1] k

/-! ### The output of the chain -/

/-- **The point `τ` of a run of `zeroCheckChain`**: the challenge of the zero-check round, read
from the first part of the view. -/
def zeroCheckPoint (k : ℕ) (v : ViewTranscript (G.zeroCheckChain k).chain.protocol) :
    Fin k → R :=
  (Generic.Transcript.split (zeroCheckProtocol R k)
    (fun _ => (G.eqWeighted.chain ![0, 1] k).chain.protocol) v).1.1

/-- **The Sum-check challenges of a run of `zeroCheckChain`, in draw order**: `chainChallenges` of
the part of the view after the zero-check round. -/
def zeroCheckChallenges (k : ℕ) (v : ViewTranscript (G.zeroCheckChain k).chain.protocol) :
    Fin k → R :=
  G.eqWeighted.chainChallenges ![0, 1] k (Generic.Transcript.split (zeroCheckProtocol R k)
    (fun _ => (G.eqWeighted.chain ![0, 1] k).chain.protocol) v).2

/-- **The output oracles of the zero-check reduction.** On every view `v` and every input
statement, the output map of the verifier of `G.zeroCheckChain k` sends the input oracle data
`data.1` to `(G.fixOracles r).f data.1`, where `r = G.zeroCheckChallenges k v` lists the Sum-check
challenges in draw order. The equation holds also on views that the verifier rejects. The
zero-check round passes the oracles through, and the chain fixes them (`outputData_chain`,
`fixOracles_eqWeighted`). -/
theorem outputData_zeroCheckChain (k : ℕ) (g : G.Stmt k)
    (v : ViewTranscript (G.zeroCheckChain k).chain.protocol)
    (data : (pathBundle (G.Oracle k) (G.zeroCheckChain k).chain.protocol v.path).Data) :
    ((G.zeroCheckChain k).verifier.outputMap g v).f data =
      (G.fixOracles (G.zeroCheckChallenges k v)).f data.1 := by
  have h := G.eqWeighted.outputData_chain ![0, 1] k
    ((Choreo.oracleAccepts (G.zeroCheckRound k)).out g
      (Generic.Transcript.split (zeroCheckProtocol R k)
        (fun _ => (G.eqWeighted.chain ![0, 1] k).chain.protocol) v).1
      ((OracleVerifier.prefixRoute
        (protocol₂ := fun _ => (G.eqWeighted.chain ![0, 1] k).chain.protocol) v).f data))
    (Generic.Transcript.split (zeroCheckProtocol R k)
        (fun _ => (G.eqWeighted.chain ![0, 1] k).chain.protocol) v).2
    ((OracleVerifier.suffixRoute
        (protocol₂ := fun _ => (G.eqWeighted.chain ![0, 1] k).chain.protocol)
        (Choreo.oracleVerifier (G.zeroCheckRound k)) g v).f data)
  rw [fixOracles_eqWeighted] at h
  exact h

/-- **The candidate output statement of the zero-check reduction.** `StageChain.Composed.out` is
the total candidate output of the verifier of `G.zeroCheckChain k`: it is defined on every view,
also on views the verifier rejects, and every statement the verifier accepts equals it. On every
view `v`, its public part from `g` is `(G.fixStmts r g, eq(τ, r), Fin.elim0)`, where
`τ = G.zeroCheckPoint k v` and `r = G.zeroCheckChallenges k v`. The zero-check round outputs the
scalar `1` and the point `τ`, and Sum-check over `G.eqWeighted` multiplies the scalar by
`eq(τ, r)` (`out_chain_snd`, `eqWeighted_fixStmts_eq_eval`). -/
theorem out_zeroCheckChain_snd (k : ℕ) (g : G.Stmt k)
    (v : ViewTranscript (G.zeroCheckChain k).chain.protocol)
    (data : (pathBundle (G.Oracle k) (G.zeroCheckChain k).chain.protocol v.path).Data) :
    ((G.zeroCheckChain k).out g v data).2 =
      (G.fixStmts (G.zeroCheckChallenges k v) g,
        (CMvPolynomial.eqPolynomial (G.zeroCheckPoint k v)).eval (G.zeroCheckChallenges k v),
        Fin.elim0) := by
  refine (G.eqWeighted.out_chain_snd ![0, 1] k _ _ _).trans ?_
  rw [← one_mul ((CMvPolynomial.eqPolynomial (G.zeroCheckPoint k v)).eval _),
    ← eqWeighted_fixStmts_eq_eval]
  rfl

/-- **The output claim of an accepted run of the zero-check reduction.** If the verifier of
`G.zeroCheckChain k` accepts the claim `g` with oracle data `data` on the view `v` and outputs
`out`, the run returns the target `out.1`, the statement `G.fixStmts r g` of `G` after the `k`
fixes, the scalar `eq(τ, r)` and the oracle data `(G.fixOracles r).f data.1`, where
`τ = G.zeroCheckPoint k v` and `r = G.zeroCheckChallenges k v`. This pair is the `some` verdict
of `OracleVerifier.run` on a transcript with view `v` and path data `data`, since its decision is
`verifyWith` on that view and data. A run through `OracleVerifier.executeWith` returns this pair
only when its `decision` callback returns `verifyWith g v data` on the same view and data. -/
theorem output_zeroCheckChain_of_verifyWith_eq_some {k : ℕ} {g : G.Stmt k}
    {v : ViewTranscript (G.zeroCheckChain k).chain.protocol}
    {data : (pathBundle (G.Oracle k) (G.zeroCheckChain k).chain.protocol v.path).Data}
    {out : R × G.eqWeighted.Stmt 0}
    (h : (G.zeroCheckChain k).verifier.verifyWith g v data = some out) :
    ((out, ((G.zeroCheckChain k).verifier.outputMap g v).f data) :
        OracleVerifier.Output (R × G.eqWeighted.Stmt 0) (G.eqWeighted.Oracle 0)) =
      ((out.1, (G.fixStmts (G.zeroCheckChallenges k v) g,
          (CMvPolynomial.eqPolynomial (G.zeroCheckPoint k v)).eval (G.zeroCheckChallenges k v),
          Fin.elim0)),
        (G.fixOracles (G.zeroCheckChallenges k v)).f data.1) := by
  rw [G.outputData_zeroCheckChain k g v data]
  refine congrArg (·, _) (Prod.ext rfl ?_)
  rw [(G.zeroCheckChain k).accepts.accepted g v data out h]
  exact G.out_zeroCheckChain_snd k g v data

/-- **The honest provers of `zeroCheckChain`**, with a private state of type `W`: the prover of
`G.zeroCheckRound k W`, then the honest Sum-check provers over `G.eqWeighted`
(`Summand.provers`). They start from `G.zeroCheckRelation inv k` and end at the final relation of
Sum-check over `G.eqWeighted` with the invariant `inv` of `G`. -/
def zeroCheckProvers {W : Type} (inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop)
    (k : ℕ) :
    StageChain.Provers (G.eqWeighted.relation ![0, 1] (fun k x o w => inv k x.1 o w) 0)
      (G.zeroCheckChain k).chain W (G.zeroCheckRelation inv k) :=
  .cons (V := Choreo.oracleVerifier (G.zeroCheckRound k)) (draw := zeroCheckDraw R k)
    (G.zeroCheckRelation inv k) (Choreo.oracleProver (G.zeroCheckRound k W)) fun _ =>
      G.eqWeighted.provers ![0, 1] (fun k x o w => inv k x.1 o w) k

/-- **The honest provers of `zeroCheckChain` are complete with error `0`**, for every invariant
`inv` of `G` that fixing a variable keeps: the zero-check round by `zeroCheckRound_completeness`,
and Sum-check by `provers_complete` with `IsFixInvariant.eqWeighted`. -/
theorem zeroCheckProvers_complete {W : Type}
    {inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop} (hinv : G.IsFixInvariant inv)
    (k : ℕ) : (G.zeroCheckProvers inv k).Complete 0 :=
  (StageChain.Provers.complete_cons _ _ _
    (fun challenges => G.zeroCheckRound_completeness k inv (.ofStateless challenges))
    fun _ => G.eqWeighted.provers_complete ![0, 1] (IsFixInvariant.eqWeighted G hinv) k).mono
      (add_zero 0).le

/-- **Perfect completeness of the zero-check reduction**, for every stateless challenge
implementation and every invariant `inv` of `G` that fixing a variable keeps: from a claim that
`G` vanishes on the cube and a prover state `w` that satisfies `inv`, the honest provers make the
verifier of `zeroCheckChain` accept, the final claim about `G.eqWeighted` is true, and the provers
hand on `w`, which satisfies `inv` for the final claim. A caller with no prover state uses
`inv := ⊤` and `IsFixInvariant.top`. -/
theorem zeroCheckChain_completeness {W : Type}
    {inv : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → W → Prop} (hinv : G.IsFixInvariant inv)
    (k : ℕ)
    (challenges :
      QueryImpl (challengeSpec oracleRoles (G.zeroCheckChain k).chain.protocol) ProbComp) :
    ((G.zeroCheckProvers inv k).reduction (G.zeroCheckChain k).compatibility).completeness
      (.ofStateless challenges) (G.zeroCheckRelation inv k)
      (G.eqWeighted.relation ![0, 1] (fun k x o w => inv k x.1 o w) 0) 0 :=
  (G.zeroCheckProvers inv k).completeness _ (G.zeroCheckProvers_complete hinv k) challenges

end Chain

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **The round-by-round soundness certificate of `zeroCheckChain`**: `zeroCheckRound_rbrSoundness`
for the zero-check round, with error `k / |R|`, then the certificate `rbrStages` of Sum-check over
`G.eqWeighted`. It is noncomputable only because the errors are extended nonnegative reals. -/
noncomputable def zeroCheckRbrStages (k : ℕ) :
    StageChain.RbrSoundnessStages (G.eqWeighted.language ![0, 1] 0) (G.zeroCheckChain k).chain
      (G.zeroCheckLanguage k) :=
  .cons _ (Choreo.oracleAccepts (G.zeroCheckRound k)) _ (G.zeroCheckRound_rbrSoundness k)
    fun _ => G.eqWeighted.rbrStages ![0, 1] k

/-- **Round-by-round soundness of the zero-check reduction**, with error
`(G.zeroCheckRbrStages k).error`: `k / |R|` at the challenge `τ` and at most `(degG + 1) / |R|` at
each challenge of Sum-check (`rbrStages_error_le`). -/
theorem zeroCheckChain_rbrSoundness (k : ℕ) :
    (G.zeroCheckChain k).verifier.rbrSoundness (G.zeroCheckLanguage k)
      (G.eqWeighted.language ![0, 1] 0) ⟨(G.zeroCheckChain k).chain.draw⟩
      (G.zeroCheckRbrStages k).error :=
  (G.zeroCheckRbrStages k).composed (G.zeroCheckChain k)

/-- Along every path of `zeroCheckChain`, the errors of `zeroCheckRbrStages` sum to at most
`k / |R| + k · (degG + 1) / |R|`: the path meets the challenge `τ` once, with error `k / |R|`, and
then at most `k` challenges of Sum-check, each with error at most `(degG + 1) / |R|`
(`sum_challengeNodesOn_combineDraw`, `rbrStages_error_le` and `card_challengeNodesOn_chain`). -/
theorem iSup_sum_zeroCheckRbrStages_error_le (k : ℕ) :
    ⨆ path : PFunctor.FreeM.Path (G.zeroCheckChain k).chain.protocol,
        ∑ c ∈ challengeNodesOn oracleRoles (G.zeroCheckChain k).chain.protocol path,
          (G.zeroCheckRbrStages k).error c ≤
      (((k : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (k : ℝ≥0∞) * ((((degG + 1 : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  have hround : ∀ (e : ℝ≥0∞) (path : PFunctor.FreeM.Path (zeroCheckProtocol R k)),
      ∑ c ∈ challengeNodesOn oracleRoles (zeroCheckProtocol R k) path, (fun _ => e) c ≤ e := by
    rintro e ⟨_, ⟨⟩⟩
    rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty,
      add_zero]
  have hchain : ∀ path : PFunctor.FreeM.Path (G.eqWeighted.chain ![0, 1] k).chain.protocol,
      ∑ c ∈ challengeNodesOn oracleRoles (G.eqWeighted.chain ![0, 1] k).chain.protocol path,
          (G.eqWeighted.rbrStages ![0, 1] k).error c ≤
        (k : ℝ≥0∞) * ((((degG + 1 : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := fun path => by
    rw [← nsmul_eq_mul]
    exact (le_iSup (fun path => ∑ c ∈ challengeNodesOn oracleRoles
      (G.eqWeighted.chain ![0, 1] k).chain.protocol path,
        (G.eqWeighted.rbrStages ![0, 1] k).error c) path).trans
      (iSup_sum_challengeNodesOn_le_nsmul (G.eqWeighted.rbrStages_error_le ![0, 1] k)
        (G.eqWeighted.card_challengeNodesOn_chain ![0, 1] k))
  exact iSup_le fun path => (sum_challengeNodesOn_combineDraw (zeroCheckProtocol R k)
    (fun _ => (G.eqWeighted.chain ![0, 1] k).chain.protocol) _ _ path).le.trans
      (add_le_add (hround _ _) (hchain _))

/-- **Soundness of the zero-check reduction**, when `R` is a finite integral domain and every
challenge is drawn uniformly. Let `G` be nonzero at some point of the cube `{0, 1}^k`. Then every
prover makes the verifier of `zeroCheckChain` output a true final claim with probability at most
`k / |R| + k · (degG + 1) / |R|`: the first term bounds the choice of `τ`
(`prob_mem_eqWeighted_language_le`), and the second is the error of Sum-check over the summand
`G.eqWeighted` of degree `degG + 1` (`chain_soundness`). -/
theorem zeroCheckChain_soundness (k : ℕ) :
    (G.zeroCheckChain k).verifier.soundness (.ofStateless ⟨(G.zeroCheckChain k).chain.draw⟩)
      (G.zeroCheckLanguage k) (G.eqWeighted.language ![0, 1] 0)
      ((((k : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (k : ℝ≥0∞) * ((((degG + 1 : ℕ) : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  have hs := OracleVerifier.soundness_of_rbrSoundness (G.zeroCheckChain_rbrSoundness k)
  rw [OracleVerifier.soundness_iff] at hs ⊢
  intro ProverOut stmt hlang p
  exact (hs ProverOut stmt hlang p).trans (G.iSup_sum_zeroCheckRbrStages_error_le k)

end Soundness

end Summand

end Sumcheck.Relative
