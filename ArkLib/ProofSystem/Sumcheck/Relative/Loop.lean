/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.Round
public import ArkLib.Interactive.Choreo.Knowledge

/-!
# The `n`-round relative Sum-check over a summand

`S.sumcheck D n W` reduces a claim about the summand `S` with `n` variables left to a claim with
none. It is a `protocol` block whose body is one `repeat downward` line: it runs `S.round D k W`
for `k = n - 1, …, 0`, and round `k` takes the claim with `k + 1` variables left to the claim with
`k` variables left. Each round draws its challenge uniformly from `R`. `W` is the type of the
prover's private state, which every round passes on, and it defaults to `Unit`.

Notation:

* `S : Summand R deg` is the summand, with degree at most `deg` in each variable.
* `D : Fin d → R` is the grid: a claim sums the summand over the points `D ∘ x`, for
  `x : Fin k → Fin d`.

```
-- S.sumcheck D n W
protocol
  input c
  repeat downward k < n, statement R × S.Stmt k, oracles S.Oracle k, witness W,
      protocol roundProtocolSpec R deg
    run S.round D k W
  input c, oracles o : S.Oracle 0
  output c, oracles o
```

The loop does not check its final claim. The final claim `((t, x), o)` holds when the constant
summand `S.poly x o` is `t` (`mem_language_zero`). `S.checkedSumcheck D E n`
(`Sumcheck/Relative/Checked.lean`) runs the final check after the loop. It needs a program
`E : S.FinalEval` that evaluates the final summand from oracle queries.

Security follows from the one-round theorems through the theorems about `Choreo.repeatDown`. The
loop is perfectly complete by `Choreo.PerfectlyComplete.repeatDown` and `round_perfectlyComplete`.
It is round-by-round sound by `Choreo.rbrSoundness_repeatDown_uniform` and `round_rbrSoundness`,
with error `sumcheckRbrError`, which is `deg / |R|` at every challenge. Every path meets `n`
challenges, and `Choreo.soundness_of_rbrSoundness_le` gives soundness with error `n * deg / |R|`.
Round-by-round knowledge soundness with witness `Unit` follows by
`Choreo.rbrKnowledgeSoundness_repeatDown_uniform`. The soundness theorems are stated for the
verifier of `S.sumcheck D n`, with `W := Unit`. The verifier is the same for every `W`
(`oracleVerifier_sumcheck`).

## Main definitions

* `Sumcheck.Relative.sumcheckProtocolSpec`: the protocol of the loop, `n` copies of `roundProtocolSpec`.
* `Sumcheck.Relative.sumcheckRbrError`: the round-by-round error of the loop, `deg / |R|` at the
  challenge of every round.
* `Sumcheck.Relative.sumcheckChallenges`, `Sumcheck.Relative.sumcheckMessages`: the challenges
  and the messages of a transcript of the loop, in the order of the rounds.
* `Sumcheck.Relative.sumcheckTarget`: the target of the final claim of the loop on a transcript.
* `Sumcheck.Relative.sumcheckRoundTargets`: the target that each round checks against.
* `Sumcheck.Relative.Summand.sumcheck`: the loop as a `Choreo` script.

## Main statements

* `Sumcheck.Relative.Summand.sumcheck_eq_repeatDown`, `Sumcheck.Relative.Summand.sumcheck_succ`:
  the loop is `Choreo.repeatDown` over the rounds, and the loop of `n + 1` rounds is round `n`
  bound to the loop of `n` rounds. Both hold by definition.
* `Sumcheck.Relative.Summand.eval_sumcheck_stmt`, `Sumcheck.Relative.Summand.eval_sumcheck_data`:
  the output statement of the loop holds `S.fixStmts r` of the input statement, and the output
  oracle data is `S.fixOracles r` of the input data, where `r` lists the challenges in draw order.
* `Sumcheck.Relative.Summand.eval_sumcheck_target`,
  `Sumcheck.Relative.Summand.eval_sumcheck_succ_target`: the target of the output claim is
  `sumcheckTarget`. It is the input target with no rounds, and the last message evaluated at the
  last challenge after `n + 1` rounds.
* `Sumcheck.Relative.Summand.eval_sumcheck_checks`,
  `Sumcheck.Relative.Summand.eval_sumcheck_checks_boolean`: the checks of the loop, one `"sum"`
  check per round. Round `i` checks its message summed over `D` (over `0` and `1` in the Boolean
  form) against the target of round `i`, which `sumcheckRoundTargets_zero` and
  `sumcheckRoundTargets_succ` describe.
* `Sumcheck.Relative.Summand.output_sumcheck_eq_of_verifyWith_eq_some`: the full statement that
  the verifier accepts, for every type of prover state.
* `Sumcheck.Relative.Summand.oracleVerifier_sumcheck`: the verifier of the loop does not depend on
  the type `W` of prover state, so the security theorems below hold for every `W`.
* `Sumcheck.Relative.Summand.sumcheck_perfectlyComplete`,
  `Sumcheck.Relative.Summand.sumcheck_completeness`,
  `Sumcheck.Relative.Summand.sumcheck_completeness_top`: the loop is perfectly complete.
* `Sumcheck.Relative.Summand.sumcheck_rbrSoundness`: round-by-round soundness with error
  `sumcheckRbrError`, at most `deg / |R|` at every challenge (`sumcheckRbrError_le`).
* `Sumcheck.Relative.Summand.sumcheck_soundness`: soundness with error `n * deg / |R|`.
* `Sumcheck.Relative.Summand.sumcheck_rbrKnowledgeSoundness`: round-by-round knowledge soundness
  with witness `Unit`.

## Implementation notes

* **Counting down needs no casts.** The loop is indexed by the number `n` of variables left. The
  `repeat downward` line gives round `k` the claim type `R × S.Stmt (k + 1)` and the oracles
  `S.Oracle (k + 1)`, which are those of `S.round D k`. The equation
  `S.sumcheck D (n + 1) = fun c => (S.round D n c).bind (S.sumcheck D n)` holds by `rfl`
  (`sumcheck_succ`), and every proof about the loop goes through the loop theorems of `Choreo`
  instead of unfolding it.
* **The tail.** The lines after the loop pass the final claim and its oracles on unchanged. The
  tail is therefore the loop of no rounds, `S.sumcheck D 0 W`, and `sumcheck_eq_repeatDown` names
  it that way.
* **Uniform challenges.** The samplers are `Choreo.uniformDraw` of the protocols. On one round
  this is `draw` (`uniformDraw_roundProtocolSpec`), the sampler of `round_rbrSoundness`.
-/

@[expose] public section

namespace Sumcheck.Relative

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly CompPoly Interactive Interaction OracleComp PFunctor FreeM
open Sumcheck.Impl.Representation (Message evaluate)

section Protocol

variable (R : Type) [CommSemiring R] (deg : ℕ)

/-- **The protocol of the `n`-round Sum-check loop**: `n` copies of `roundProtocolSpec R deg`, in the
order of `Choreo.repeatDownProtocolSpec`, with no moves after them. -/
abbrev sumcheckProtocolSpec (n : ℕ) : OracleProtocolSpec :=
  Choreo.repeatDownProtocolSpec (fun _ => roundProtocolSpec R deg) n OracleProtocolSpec.done

/-- The uniform sampler of one round is `draw`: the challenge after the round message is drawn
with `$ᵗ R`. -/
theorem uniformDraw_roundProtocolSpec [SampleableType R] :
    Choreo.uniformDraw (roundProtocolSpec R deg) = draw R deg := by
  funext c
  match c with
  | ⟨.inl ⟨⟩, h⟩ => exact nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => rfl
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => exact n.elim

/-- **The challenges of a transcript of the loop, in draw order.** Entry `0` is the challenge of
the first round, which runs with `n` variables left. The transcript of each round is `⟨g, r, ⟨⟩⟩`,
and the function reads `r` from it. -/
def sumcheckChallenges : (n : ℕ) → OracleTranscript (sumcheckProtocolSpec R deg n) → Fin n → R
  | 0, _ => Fin.elim0
  | n + 1, ⟨_, r, tr⟩ => Fin.cons r (sumcheckChallenges n tr)

/-- **The messages of a transcript of the loop, in send order.** Entry `0` is the message of the
first round, which runs with `n` variables left. The transcript of each round is `⟨g, r, ⟨⟩⟩`,
and the function reads `g` from it. -/
def sumcheckMessages :
    (n : ℕ) → OracleTranscript (sumcheckProtocolSpec R deg n) → Fin n → Message R deg
  | 0, _ => Fin.elim0
  | n + 1, ⟨g, _, tr⟩ => Fin.cons g (sumcheckMessages n tr)

/-- **The target of the final claim of the loop**, from the input target `t`. Each round replaces
the target by its message `g` evaluated at its challenge `r`. With no rounds the target stays `t`
(`sumcheckTarget_zero`); after `n + 1` rounds it is the last message evaluated at the last
challenge (`sumcheckTarget_succ`). -/
def sumcheckTarget : (n : ℕ) → R → OracleTranscript (sumcheckProtocolSpec R deg n) → R
  | 0, t, _ => t
  | n + 1, _, ⟨g, r, tr⟩ => sumcheckTarget n (evaluate R deg g r) tr

/-- **The target that each round checks against**, from the input target `t`. Entry `0` is `t`,
the target of the first round. Entry `i + 1` is the message of round `i` evaluated at the
challenge of round `i` (`sumcheckRoundTargets_succ`): the target that round `i` passes on. -/
def sumcheckRoundTargets : (n : ℕ) → R → OracleTranscript (sumcheckProtocolSpec R deg n) → Fin n → R
  | 0, _, _ => Fin.elim0
  | n + 1, t, ⟨g, r, tr⟩ => Fin.cons t (sumcheckRoundTargets n (evaluate R deg g r) tr)

/-- The first round checks against the input target. -/
@[simp]
theorem sumcheckRoundTargets_zero (n : ℕ) (t : R)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg (n + 1))) :
    sumcheckRoundTargets R deg (n + 1) t tr 0 = t := by
  obtain ⟨g, r, tr⟩ := tr
  rfl

/-- **The target of round `i + 1`** is the message of round `i` evaluated at the challenge of
round `i`. -/
theorem sumcheckRoundTargets_succ (n : ℕ) (t : R)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg (n + 1))) (i : Fin n) :
    sumcheckRoundTargets R deg (n + 1) t tr i.succ =
      evaluate R deg (sumcheckMessages R deg (n + 1) tr i.castSucc)
        (sumcheckChallenges R deg (n + 1) tr i.castSucc) := by
  induction n generalizing t with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨g, r, tr⟩ := tr
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sumcheckRoundTargets_zero R deg n (evaluate R deg g r) tr
    · exact ih (evaluate R deg g r) tr j

/-- With no rounds, the target of the final claim is the input target. -/
@[simp]
theorem sumcheckTarget_zero (t : R) (tr : OracleTranscript (sumcheckProtocolSpec R deg 0)) :
    sumcheckTarget R deg 0 t tr = t :=
  rfl

/-- **The target after `n + 1` rounds** is the last message evaluated at the last challenge: the
message and the challenge of the round with one variable left, entry `Fin.last n` of
`sumcheckMessages` and of `sumcheckChallenges`. It does not depend on the input target. -/
theorem sumcheckTarget_succ (n : ℕ) (t : R)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg (n + 1))) :
    sumcheckTarget R deg (n + 1) t tr =
      evaluate R deg (sumcheckMessages R deg (n + 1) tr (Fin.last n))
        (sumcheckChallenges R deg (n + 1) tr (Fin.last n)) := by
  induction n generalizing t with
  | zero =>
    obtain ⟨g, r, ⟨⟩⟩ := tr
    rfl
  | succ n ih =>
    obtain ⟨g, r, tr⟩ := tr
    rw [← Fin.succ_last]
    exact ih (evaluate R deg g r) tr

/-- Every path of one round meets its one challenge: the sum of a constant `e` over the challenges
on a path is at most `e`. -/
theorem sum_challengeNodesOn_roundProtocolSpec_le (e : ℝ≥0∞) (path : Path (roundProtocolSpec R deg)) :
    ∑ c ∈ challengeNodesOn oracleRoles (roundProtocolSpec R deg) path, (fun _ => e) c ≤ e := by
  rcases path with ⟨_, _, ⟨⟩⟩
  rw [sum_challengeNodesOn_sender (h := rfl), sum_challengeNodesOn_receiver (h := rfl),
    challengeNodesOn_pure, Finset.sum_empty, add_zero]

variable [Fintype R]

/-- **The round-by-round error of the loop**: `deg / |R|` at the challenge of every round. It
combines the errors of the rounds with `Choreo.repeatDownNodes`, and `sumcheckRbrError_le` bounds
it by `deg / |R|` at every challenge. It is noncomputable only because the error is a real
number. -/
noncomputable def sumcheckRbrError (n : ℕ) :
    ChallengeNode oracleRoles (sumcheckProtocolSpec R deg n) → ℝ≥0∞ :=
  Choreo.repeatDownNodes (M := fun _ => ℝ≥0∞) n OracleProtocolSpec.done
    (fun _ _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) fun _ => 0

/-- The round-by-round error of the loop is at most `deg / |R|` at every challenge. -/
theorem sumcheckRbrError_le (n : ℕ) (c : ChallengeNode oracleRoles (sumcheckProtocolSpec R deg n)) :
    sumcheckRbrError R deg n c ≤ (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  Choreo.repeatDownNodes_le n _ _ _ (fun _ _ => le_rfl) (fun _ => bot_le) c

/-- **The error along a path of the loop.** Every path meets the `n` challenges of the rounds once
each, and the errors along it sum to at most `n * deg / |R|`. -/
theorem sum_challengeNodesOn_sumcheckRbrError_le (n : ℕ)
    (path : Path (sumcheckProtocolSpec R deg n)) :
    ∑ c ∈ challengeNodesOn oracleRoles (sumcheckProtocolSpec R deg n) path, sumcheckRbrError R deg n c ≤
      (n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  refine (Choreo.sum_challengeNodesOn_repeatDownNodes_le n OracleProtocolSpec.done _ _
    (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) 0
    (fun _ => sum_challengeNodesOn_roundProtocolSpec_le R deg _)
    (fun path => by rcases path with ⟨⟩; simp) path).trans_eq ?_
  simp [nsmul_eq_mul]

end Protocol

namespace Summand

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} (S : Summand R deg)
  {d : ℕ} (D : Fin d → R)

section Loop

variable [Nontrivial R]

/-- **The `n`-round relative Sum-check over the summand `S`**, from claims with `n` variables left
to claims with none. It runs `S.round D k W` for `k = n - 1, …, 0`, and each round draws its
challenge from `R`. The prover's private state has type `W`, which defaults to `Unit`, and every
round passes it on. The lines after the loop pass the final claim and its oracles on unchanged:
the loop does not check the final claim. The `input` line after the loop names the oracles at the
end of the loop, those of the claim with no variables left, `S.Oracle 0`. -/
def sumcheck (n : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt n) (S.Oracle n) (R × S.Stmt 0) (S.Oracle 0)
      (sumcheckProtocolSpec R deg n) W W :=
  protocol
    input c
    repeat downward k < n, statement R × S.Stmt k, oracles S.Oracle k, witness W,
        protocol roundProtocolSpec R deg
      run S.round D k W
    input c, oracles o : S.Oracle 0
    output c, oracles o

/-- **The loop is `Choreo.repeatDown` over the rounds.** Its tail is the loop of no rounds,
which passes the final claim and its oracles on. -/
theorem sumcheck_eq_repeatDown (n : ℕ) (W : Type) :
    S.sumcheck D n W =
      Choreo.repeatDown (T := fun k => R × S.Stmt k) (B := S.Oracle) (W := fun _ => W)
        (p := fun _ => roundProtocolSpec R deg) n (fun k => S.round D k W) (S.sumcheck D 0 W) :=
  rfl

/-- **The loop peels its first round off the front**, by definition: the loop of `n + 1` rounds
is round `n`, with `n + 1` variables left, bound to the loop of `n` rounds. -/
theorem sumcheck_succ (n : ℕ) (W : Type) :
    S.sumcheck D (n + 1) W = fun c => (S.round D n W c).bind (S.sumcheck D n W) :=
  rfl

/-- **The public part of the loop does not depend on the prover state.** On every claim `c`, the
script `S.sumcheck D n W c` has the public part of `S.sumcheck D n Unit c`: each round has the
same public part for every `W`, and `Choreo.toPublic_bind` composes the rounds. -/
theorem toPublic_sumcheck (n : ℕ) (W : Type) (c : R × S.Stmt n) :
    (S.sumcheck D n W c).toPublic = (S.sumcheck D n Unit c).toPublic := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((S.round D n W c).bind (S.sumcheck D n W)).toPublic =
      ((S.round D n Unit c).bind (S.sumcheck D n Unit)).toPublic
    rw [Choreo.toPublic_bind, Choreo.toPublic_bind]
    have h : (fun (_ : Path (roundProtocolSpec R deg)) mid => (S.sumcheck D n W mid).toPublic) =
        fun _ mid => (S.sumcheck D n Unit mid).toPublic :=
      funext fun _ => funext ih
    rw [h]
    rfl

/-- **The verifier of the loop does not depend on the prover state.** The script of
`S.sumcheck D n W` differs from that of `S.sumcheck D n`, where `W := Unit`, only in the prover's
private state, which the verifier never reads. The security theorems about the verifier of
`S.sumcheck D n` (`sumcheck_rbrSoundness`, `sumcheck_soundness`,
`sumcheck_rbrKnowledgeSoundness`) therefore hold for the verifier of `S.sumcheck D n W`. -/
theorem oracleVerifier_sumcheck (n : ℕ) (W : Type) :
    Choreo.oracleVerifier (S.sumcheck D n W) = Choreo.oracleVerifier (S.sumcheck D n) :=
  Choreo.oracleVerifier_eq_of_toPublic_eq _ _ (S.toPublic_sumcheck D n W)

/-! ### The output of the loop -/

/-- **The output statement of the loop.** On every transcript `tr`, also a rejected one, the
public part of the output statement from `(t, x)` is `S.fixStmts r x`, where
`r = sumcheckChallenges R deg n tr` lists the challenges in draw order. Each round outputs
`S.fixStmt r` of its input statement (`eval_round`). -/
theorem eval_sumcheck_stmt (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg n)) :
    ((S.sumcheck D n W c).eval o tr).2.1.2 =
      S.fixStmts (sumcheckChallenges R deg n tr) c.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨g, r, tr⟩ := tr
    obtain ⟨t, x⟩ := c
    have h := Choreo.eval_bind (S.round D n W (t, x)) (S.sumcheck D n W) o
      (⟨g, r, ⟨⟩⟩ : OracleTranscript (roundProtocolSpec R deg)) tr
    rw [eval_round] at h
    exact (congrArg (fun e => e.2.1.2) h).trans
      (ih (evaluate R deg g r, S.fixStmt r x) ((S.fixOracle r).f o) tr)

/-- **The output oracle data of the loop.** On every transcript `tr`, also a rejected one, the
loop sends the input oracle data `o` to `(S.fixOracles r).f o`, where
`r = sumcheckChallenges R deg n tr` lists the challenges in draw order. Each round sends its
input data to `(S.fixOracle r).f` of it (`eval_round`). -/
theorem eval_sumcheck_data (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg n)) :
    ((S.sumcheck D n W c).eval o tr).2.2 = (S.fixOracles (sumcheckChallenges R deg n tr)).f o := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨g, r, tr⟩ := tr
    obtain ⟨t, x⟩ := c
    have h := Choreo.eval_bind (S.round D n W (t, x)) (S.sumcheck D n W) o
      (⟨g, r, ⟨⟩⟩ : OracleTranscript (roundProtocolSpec R deg)) tr
    rw [eval_round] at h
    exact (congrArg (fun e => e.2.2) h).trans
      (ih (evaluate R deg g r, S.fixStmt r x) ((S.fixOracle r).f o) tr)

/-- **The target of the output claim of the loop.** On every transcript `tr`, also a rejected
one, the target of the output claim from `(t, x)` is `sumcheckTarget R deg n t tr`: `t` itself
with no rounds (`sumcheckTarget_zero`), and the last message evaluated at the last challenge after
`n + 1` rounds (`sumcheckTarget_succ`, `eval_sumcheck_succ_target`). Each round outputs the target
`g(r)` (`eval_round`). -/
theorem eval_sumcheck_target (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg n)) :
    ((S.sumcheck D n W c).eval o tr).2.1.1 = sumcheckTarget R deg n c.1 tr := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨g, r, tr⟩ := tr
    obtain ⟨t, x⟩ := c
    have h := Choreo.eval_bind (S.round D n W (t, x)) (S.sumcheck D n W) o
      (⟨g, r, ⟨⟩⟩ : OracleTranscript (roundProtocolSpec R deg)) tr
    rw [eval_round] at h
    exact (congrArg (fun e => e.2.1.1) h).trans
      (ih (evaluate R deg g r, S.fixStmt r x) ((S.fixOracle r).f o) tr)

/-- **The target of the output claim after `n + 1` rounds** is the last message evaluated at the
last challenge: entry `Fin.last n` of `sumcheckMessages R deg (n + 1) tr`, evaluated at entry
`Fin.last n` of `sumcheckChallenges R deg (n + 1) tr`. These are the message and the challenge of
the round with one variable left. -/
theorem eval_sumcheck_succ_target (n : ℕ) (W : Type) (c : R × S.Stmt (n + 1))
    (o : (S.Oracle (n + 1)).Data) (tr : OracleTranscript (sumcheckProtocolSpec R deg (n + 1))) :
    ((S.sumcheck D (n + 1) W c).eval o tr).2.1.1 =
      evaluate R deg (sumcheckMessages R deg (n + 1) tr (Fin.last n))
        (sumcheckChallenges R deg (n + 1) tr (Fin.last n)) := by
  rw [eval_sumcheck_target, sumcheckTarget_succ]

/-- **The output statement of the loop**, both parts: on every transcript `tr`, also a rejected
one, the loop outputs the claim `(sumcheckTarget R deg n c.1 tr, S.fixStmts r c.2)` from the claim
`c`, where `r = sumcheckChallenges R deg n tr`. It combines `eval_sumcheck_target` and
`eval_sumcheck_stmt`. -/
theorem eval_sumcheck_out (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg n)) :
    ((S.sumcheck D n W c).eval o tr).2.1 =
      (sumcheckTarget R deg n c.1 tr, S.fixStmts (sumcheckChallenges R deg n tr) c.2) :=
  Prod.ext (S.eval_sumcheck_target D n W c o tr) (S.eval_sumcheck_stmt D n W c o tr)

/-- **The checks of the loop.** On every transcript `tr`, also a rejected one, the loop from the
claim `(t, x)` makes one `"sum"` check per round, in the order of the rounds. Round `i` checks that
its message `gᵢ` summed over the points `D` is the target of round `i`: `t` for the first round
(`sumcheckRoundTargets_zero`), and `gᵢ₋₁(rᵢ₋₁)` after it (`sumcheckRoundTargets_succ`). Each
round makes the check of `eval_round`. -/
theorem eval_sumcheck_checks (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg n)) :
    ((S.sumcheck D n W c).eval o tr).1 =
      List.ofFn fun i => ⟨"sum", decide
        (∑ j, evaluate R deg (sumcheckMessages R deg n tr i) (D j) =
          sumcheckRoundTargets R deg n c.1 tr i)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨g, r, tr⟩ := tr
    obtain ⟨t, x⟩ := c
    have h := Choreo.eval_bind (S.round D n W (t, x)) (S.sumcheck D n W) o
      (⟨g, r, ⟨⟩⟩ : OracleTranscript (roundProtocolSpec R deg)) tr
    rw [eval_round] at h
    refine (congrArg (fun e => e.1) h).trans ?_
    rw [List.ofFn_succ]
    exact congrArg (List.cons _)
      (ih (evaluate R deg g r, S.fixStmt r x) ((S.fixOracle r).f o) tr)

/-- **The checks of the loop over the Boolean points `0` and `1`.** Round `i` checks
`gᵢ(0) + gᵢ(1)` against the target of round `i`: the input target `t` for the first round, and
`gᵢ₋₁(rᵢ₋₁)` after it. It is `eval_sumcheck_checks` with `D = ![0, 1]`. -/
theorem eval_sumcheck_checks_boolean (n : ℕ) (W : Type) (c : R × S.Stmt n)
    (o : (S.Oracle n).Data) (tr : OracleTranscript (sumcheckProtocolSpec R deg n)) :
    ((S.sumcheck ![0, 1] n W c).eval o tr).1 =
      List.ofFn fun i => ⟨"sum", decide
        (evaluate R deg (sumcheckMessages R deg n tr i) 0 +
            evaluate R deg (sumcheckMessages R deg n tr i) 1 =
          sumcheckRoundTargets R deg n c.1 tr i)⟩ := by
  rw [eval_sumcheck_checks]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **The accepted statement of the loop**, for every type `W` of prover state. If the verifier of
`S.sumcheck D n W` accepts the claim `c` with oracle data `o` on the transcript `tr` and outputs
the statement `out`, then `out = (sumcheckTarget R deg n c.1 tr, S.fixStmts r c.2)`, where
`r = sumcheckChallenges R deg n tr` lists the challenges in draw order. The output oracle data is
`(S.fixOracles r).f o` (`eval_sumcheck_data`). -/
theorem output_sumcheck_eq_of_verifyWith_eq_some {n : ℕ} {W : Type} {c : R × S.Stmt n}
    {o : (S.Oracle n).Data} {tr : OracleTranscript (sumcheckProtocolSpec R deg n)}
    {out : R × S.Stmt 0}
    (h : (Choreo.oracleVerifier (S.sumcheck D n W)).verifyWith c
      (toView (sumcheckProtocolSpec R deg n) tr) (o, viewMessages (sumcheckProtocolSpec R deg n) tr) =
        some out) :
    out = (sumcheckTarget R deg n c.1 tr, S.fixStmts (sumcheckChallenges R deg n tr) c.2) := by
  rw [Choreo.oracleVerifier_verifyWith_eq_some_iff] at h
  rw [← h.2]
  exact S.eval_sumcheck_out D n W c o tr

/-! ### Completeness -/

/-- The loop of no rounds passes every claim, its oracle data and the prover's state on unchanged,
and the verifier accepts it. -/
theorem sumcheck_zero_perfectlyComplete {W : Type}
    (rel : Set (((R × S.Stmt 0) × (S.Oracle 0).Data) × W)) :
    Choreo.PerfectlyComplete (S.sumcheck D 0 W) rel rel := by
  intro stmt w hrel obs hobs
  simp only [sumcheck, Choreo.repeatDown, Choreo.jointRun, Choreo.withInputOracles] at hobs
  erw [Choreo.jointRunAux_finish, support_pure, Set.mem_singleton_iff] at hobs
  subst hobs
  exact ⟨rfl, hrel⟩

/-- **Perfect completeness of the loop**, for every type `W` of prover state and every invariant
`inv` that fixing a variable keeps: from a true claim with `n` variables left and a prover state
that satisfies `inv`, every honest run makes the verifier accept, the final claim is true, and the
final prover state satisfies `inv`. Each round is perfectly complete (`round_perfectlyComplete`),
and `Choreo.PerfectlyComplete.repeatDown` composes the rounds. -/
theorem sumcheck_perfectlyComplete (n : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.sumcheck D n W) (S.relation D inv n) (S.relation D inv 0) :=
  Choreo.PerfectlyComplete.repeatDown (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => W) (p := fun _ => roundProtocolSpec R deg) n (S.relation D inv)
    (fun k => S.round_perfectlyComplete D k inv hinv)
    (S.sumcheck_zero_perfectlyComplete D (S.relation D inv 0))

/-- **Completeness of the loop as an oracle reduction**, with error `0` for every challenge oracle
`oracle`, every type `W` of prover state and every invariant `inv` that fixing a variable keeps
(`sumcheck_perfectlyComplete`). -/
theorem sumcheck_completeness (n : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (sumcheckProtocolSpec R deg n))) :
    (Choreo.oracleReduction (S.sumcheck D n W)).completeness oracle
      (S.relation D inv n) (S.relation D inv 0) 0 :=
  (S.sumcheck_perfectlyComplete D n inv hinv).completeness oracle

/-- **Completeness of the loop on the true claims**, with error `0` for every challenge oracle:
from a true claim with `n` variables left, the verifier accepts and the final claim is true. It
is `sumcheck_completeness` with the invariant `⊤` (`relation_top`). -/
theorem sumcheck_completeness_top (n : ℕ)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (sumcheckProtocolSpec R deg n))) :
    (Choreo.oracleReduction (S.sumcheck D n)).completeness oracle
      {q | q.1 ∈ S.language D n} {q | q.1 ∈ S.language D 0} 0 := by
  have h := S.sumcheck_completeness D n (W := Unit) ⊤ IsFixInvariant.top oracle
  rwa [relation_top, relation_top] at h

end Loop

/-! ### Soundness -/

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

omit [Fintype R] [SampleableType R] in
/-- The loop of no rounds is round-by-round sound from the final language to itself, with error
`0`: it has no challenges and outputs its input claim. -/
theorem sumcheck_zero_rbrSoundness :
    (Choreo.oracleVerifier (S.sumcheck D 0)).rbrSoundness (S.language D 0) (S.language D 0)
      ⟨Choreo.uniformDraw OracleProtocolSpec.done⟩ (fun _ => 0) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun x hx => ?_
  refine .done fun _ hacc => hx ?_
  exact ((Choreo.oracleVerifier_validAcceptance_iff _ x.1 x.2 _ _).mp hacc).2

/-- **Round-by-round soundness of the loop**, with the error `sumcheckRbrError`, which is at most
`deg / |R|` at every challenge (`sumcheckRbrError_le`), when `R` is a finite commutative semiring
satisfying `IsDomain R` and the challenges are uniform. Each round is round-by-round sound
(`round_rbrSoundness`), and `Choreo.rbrSoundness_repeatDown_uniform` composes the rounds. -/
theorem sumcheck_rbrSoundness (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheck D n)).rbrSoundness (S.language D n) (S.language D 0)
      ⟨Choreo.uniformDraw (sumcheckProtocolSpec R deg n)⟩ (sumcheckRbrError R deg n) :=
  Choreo.rbrSoundness_repeatDown_uniform (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => Unit) (p := fun _ => roundProtocolSpec R deg) n (fun k => S.round D k)
    (S.sumcheck D 0) (S.language D) _
    (fun k => uniformDraw_roundProtocolSpec R deg ▸ S.round_rbrSoundness D k)
    (S.sumcheck_zero_rbrSoundness D)

/-- **Soundness of the loop**, with error `n * deg / |R|`, when `R` is a finite commutative semiring
satisfying `IsDomain R` and the challenges are uniform. Let the input claim be false, with `n`
variables left. Then every prover makes the verifier output a true final claim with probability at
most `n * deg / |R|`. The errors of `sumcheck_rbrSoundness` sum to this bound along every path
(`sum_challengeNodesOn_sumcheckRbrError_le`). -/
theorem sumcheck_soundness (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheck D n)).soundness
      (.ofStateless ⟨Choreo.uniformDraw (sumcheckProtocolSpec R deg n)⟩) (S.language D n)
      (S.language D 0) ((n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  Choreo.soundness_of_rbrSoundness_le (S.sumcheck_rbrSoundness D n)
    (sum_challengeNodesOn_sumcheckRbrError_le R deg n)

/-- **Round-by-round knowledge soundness of the loop**, with witness `Unit` and the errors of
`sumcheck_rbrSoundness`. The input relation holds at `(c, ())` when `c` is a true claim with `n`
variables left, and a valid output is a true final claim. Each round is round-by-round knowledge
sound by `Choreo.rbrKnowledgeSoundness_of_rbrSoundness`, and
`Choreo.rbrKnowledgeSoundness_repeatDown_uniform` composes the rounds. -/
theorem sumcheck_rbrKnowledgeSoundness (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheck D n)).rbrKnowledgeSoundnessOfNodes
      (fun c (_ : Unit) => c ∈ S.language D n) (fun _ _ out (_ : Unit) => out ∈ S.language D 0)
      ⟨Choreo.uniformDraw (sumcheckProtocolSpec R deg n)⟩ (sumcheckRbrError R deg n) :=
  Choreo.rbrKnowledgeSoundness_repeatDown_uniform (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => Unit) (p := fun _ => roundProtocolSpec R deg) (Wit := fun _ => Unit) n
    (fun k => S.round D k) (S.sumcheck D 0) (fun k c _ => c ∈ S.language D k) _
    (fun k => Choreo.rbrKnowledgeSoundness_of_rbrSoundness
      (uniformDraw_roundProtocolSpec R deg ▸ S.round_rbrSoundness D k))
    (Choreo.rbrKnowledgeSoundness_of_rbrSoundness (S.sumcheck_zero_rbrSoundness D))

end Soundness

end Summand

end Sumcheck.Relative
