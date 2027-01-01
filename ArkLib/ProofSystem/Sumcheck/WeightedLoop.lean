/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.WeightedRound
public import ArkLib.ProofSystem.Sumcheck.CodecLoop

/-!
# The `n`-round weighted Sum-check with a codec

`S.sumcheckWith C n W` reduces a weighted claim about `S : WeightedSummand R deg d` with `n`
variables left to a weighted claim with none, with every round polynomial sent through the codec
`C`. It is a `protocol` block whose body is one `repeat downward` line: it runs
`S.roundWith C k W` for `k = n - 1, …, 0`.

```
-- S.sumcheckWith C n W
protocol
  input c
  repeat downward k < n, statement R × S.Stmt k, oracles S.Oracle k, witness W,
      protocol C.roundProtocolSpec
    run S.roundWith C k W
  input c, oracles o : S.Oracle 0
  output c, oracles o
```

The loop does not check its final claim. With no variables left the weights form the empty
product, and the final claim `((t, x), o)` holds when the constant summand `S.poly x o` is `t`
(`WeightedSummand.language_zero`). A `FinalEval` of `S.toSummand` decides it.

**Read-back.** A codec changes only the wire: on every transcript, the loop with `C` checks and
outputs what the loop with the plain codec does on the decoded transcript `S.decodeTranscript C n
c tr` (`eval_sumcheckWith`). Each message decodes against the rule of its round's statement and
the target of its round. The loop with the plain codec runs on the transcripts of
`sumcheckProtocolSpec R deg n`, and its read-back theorems use the transcript functions of
`Sumcheck/Loop.lean`. Its output statement is `S.fixStmts r x`, its output oracle data is
`(S.fixOracles r).f o`, its target is `sumcheckTarget`, and round `i` checks
`∑ j, S.weight x i j · gᵢ(S.grid j)` against the target of round `i`
(`eval_sumcheckWith_checks`). The tail-weight law turns the first weights of round `i`'s own
statement into the weights `S.weight x i` of the input statement.

**Security.** The loop is perfectly complete when the codec is lawful for every round's rule
(`sumcheckWith_perfectlyComplete`). It is round-by-round sound with error `deg / |R|` at every
challenge, and sound with error `n * deg / |R|`, for every codec (`sumcheckWith_rbrSoundness`,
`sumcheckWith_nonAdaptiveSoundness`). The rounds compose through `Choreo.rbrSoundness_repeatDown`
and `Choreo.rbrKnowledgeSoundness_repeatDown`, with the error `C.sumcheckRbrError n` of the
loop of `Sumcheck/CodecLoop.lean`.

## Main definitions

* `Sumcheck.WeightedSummand.sumcheckWith`: the weighted loop with the codec `C` as a
  `Choreo` script.
* `Sumcheck.WeightedSummand.decodeTranscript`: the transcript of the loop with the plain
  codec that a transcript with the codec decodes to.

## Main results

* `Sumcheck.WeightedSummand.eval_sumcheckWith`: the loop with a codec checks and outputs
  what the loop with the plain codec does on the decoded transcript.
* `Sumcheck.WeightedSummand.eval_sumcheckWith_output`,
  `Sumcheck.WeightedSummand.eval_sumcheckWith_stmt`,
  `Sumcheck.WeightedSummand.eval_sumcheckWith_data`,
  `Sumcheck.WeightedSummand.eval_sumcheckWith_target`,
  `Sumcheck.WeightedSummand.eval_sumcheckWith_checks`: the output and the checks of the
  loop with the plain codec.
* `Sumcheck.WeightedSummand.eval_sumcheckWith_checks_of_determines`,
  `Sumcheck.WeightedSummand.validAcceptance_sumcheckWith_iff_of_determines`: when the codec
  determines each rule, every round passes and only the final claim remains to check.
* `Sumcheck.WeightedSummand.sumcheckWith_perfectlyComplete`,
  `Sumcheck.WeightedSummand.sumcheckWith_completeness`: the loop is perfectly complete
  when the codec is lawful for the rules of the rounds.
* `Sumcheck.WeightedSummand.sumcheckWith_rbrSoundness`,
  `Sumcheck.WeightedSummand.sumcheckWith_nonAdaptiveSoundness`,
  `Sumcheck.WeightedSummand.sumcheckWith_rbrKnowledgeSoundness`: round-by-round soundness
  with error `deg / |R|` at every challenge, soundness with error `n * deg / |R|`, and
  round-by-round knowledge soundness with witness `Unit`, for every codec.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace Sumcheck.WeightedSummand

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly CompPoly Interactive Interaction OracleComp PFunctor FreeM
open Sumcheck.Impl.Representation (Message evaluate)

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg d : ℕ} (S : WeightedSummand R deg d)
  (C : Codec R deg)

/-- **The transcript of the loop with the plain codec that a transcript with the codec `C`
decodes to**, from the input claim `c = (t, x)`. The first message decodes against the rule
`S.rule x` and the target `t` to `g = C.decode (S.rule x) t msg`. The later messages decode
against the claim that the first round passes on, `(g(r), S.fixStmt r x)`. The challenges stay as
they are. -/
def decodeTranscript :
    (n : ℕ) → R × S.Stmt n → OracleTranscript (C.sumcheckProtocolSpec n) →
      OracleTranscript (sumcheckProtocolSpec R deg n)
  | 0, _, tr => tr
  | n + 1, c, ⟨msg, r, tr⟩ =>
    let g := C.decode (S.rule c.2) c.1 msg
    ⟨g, r, decodeTranscript n (evaluate R deg g r, S.fixStmt r c.2) tr⟩

section Loop

variable [Nontrivial R]

/-- **The `n`-round weighted Sum-check over `S` with the codec `C`**, from weighted
claims with `n` variables left to weighted claims with none. It runs `S.roundWith C k W` for
`k = n - 1, …, 0`, and each round draws its challenge from `R`. The prover's private state has
type `W`, which defaults to `Unit`, and every round passes it on. The lines after the loop pass
the final claim and its oracles on unchanged: the loop does not check the final claim. -/
def sumcheckWith (n : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt n) (S.Oracle n) (R × S.Stmt 0) (S.Oracle 0)
      (C.sumcheckProtocolSpec n) W W :=
  protocol
    input c
    repeat downward k < n, statement R × S.Stmt k, oracles S.Oracle k, witness W,
        protocol C.roundProtocolSpec
      run S.roundWith C k W
    input c, oracles o : S.Oracle 0
    output c, oracles o

/-- **The weighted loop is `Choreo.repeatDown` over the weighted rounds.** Its tail is the loop
of no rounds, which passes the final claim and its oracles on. -/
theorem sumcheckWith_eq_repeatDown (n : ℕ) (W : Type) :
    S.sumcheckWith C n W =
      Choreo.repeatDown (T := fun k => R × S.Stmt k) (B := S.Oracle) (W := fun _ => W)
        (p := fun _ => C.roundProtocolSpec) n (fun k => S.roundWith C k W)
        (S.sumcheckWith C 0 W) :=
  rfl

/-- **The weighted loop peels its first round off the front**, by definition. -/
theorem sumcheckWith_succ (n : ℕ) (W : Type) :
    S.sumcheckWith C (n + 1) W = fun c => (S.roundWith C n W c).bind (S.sumcheckWith C n W) :=
  rfl

/-- **The public part of the weighted loop does not depend on the prover state.** Each round has
the same public part for every `W`, and `Choreo.toPublic_bind` composes the rounds. -/
theorem toPublic_sumcheckWith (n : ℕ) (W : Type) (c : R × S.Stmt n) :
    (S.sumcheckWith C n W c).toPublic = (S.sumcheckWith C n Unit c).toPublic := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((S.roundWith C n W c).bind (S.sumcheckWith C n W)).toPublic =
      ((S.roundWith C n Unit c).bind (S.sumcheckWith C n Unit)).toPublic
    rw [Choreo.toPublic_bind, Choreo.toPublic_bind]
    have h : (fun (_ : Path C.roundProtocolSpec) mid => (S.sumcheckWith C n W mid).toPublic) =
        fun _ mid => (S.sumcheckWith C n Unit mid).toPublic :=
      funext fun _ => funext ih
    rw [h]
    rfl

/-- **The verifier of the weighted loop does not depend on the prover state.** The security
theorems about the verifier of `S.sumcheckWith C n` therefore hold for the verifier of
`S.sumcheckWith C n W`. -/
theorem oracleVerifier_sumcheckWith (n : ℕ) (W : Type) :
    Choreo.oracleVerifier (S.sumcheckWith C n W) = Choreo.oracleVerifier (S.sumcheckWith C n) :=
  Choreo.oracleVerifier_eq_of_toPublic_eq _ _ (S.toPublic_sumcheckWith C n W)

/-! ### The output of the loop -/

/-- **A codec changes only the wire of the weighted loop.** On every transcript `tr`, also a
rejected one, the loop with the codec `C` from the claim `c` makes the checks and outputs the claim
and oracle data that the loop with the plain codec makes on the decoded transcript
`S.decodeTranscript C n c tr`. Each round does so on its decoded message
(`eval_roundWith_eq_plain`). -/
theorem eval_sumcheckWith (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (C.sumcheckProtocolSpec n)) :
    (S.sumcheckWith C n W c).eval o tr =
      (S.sumcheckWith .plain n W c).eval o (S.decodeTranscript C n c tr) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨msg, r, tr⟩ := tr
    obtain ⟨t, x⟩ := c
    have h₁ := Choreo.eval_bind (S.roundWith C n W (t, x)) (S.sumcheckWith C n W) o
      (⟨msg, r, ⟨⟩⟩ : OracleTranscript C.roundProtocolSpec) tr
    have h₂ := Choreo.eval_bind (S.roundWith .plain n W (t, x)) (S.sumcheckWith .plain n W) o
      (⟨C.decode (S.rule x) t msg, r, ⟨⟩⟩ : OracleTranscript (roundProtocolSpec R deg))
      (S.decodeTranscript C n (evaluate R deg (C.decode (S.rule x) t msg) r, S.fixStmt r x) tr)
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [eval_roundWith, eval_roundWith]
    exact congrArg (fun e => ([_] ++ e.1, e.2.1, e.2.2))
      (ih (evaluate R deg (C.decode (S.rule x) t msg) r, S.fixStmt r x) ((S.fixOracle r).f o)
        tr)

/-- **The output of the weighted loop with the plain codec.** On every transcript `tr`, also a
rejected one, the loop from the claim `(t, x)` with oracle data `o` outputs the target
`sumcheckTarget R deg n t tr`, the statement `S.fixStmts r x` and the oracle data
`(S.fixOracles r).f o`, where `r = sumcheckChallenges R deg n tr` lists the challenges in draw
order. `eval_sumcheckWith_stmt`, `eval_sumcheckWith_data` and `eval_sumcheckWith_target` are its
three components. -/
theorem eval_sumcheckWith_output (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg n)) :
    ((S.sumcheckWith .plain n W c).eval o tr).2 =
      ((sumcheckTarget R deg n c.1 tr, S.fixStmts (sumcheckChallenges R deg n tr) c.2),
        (S.fixOracles (sumcheckChallenges R deg n tr)).f o) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨g, r, tr⟩ := tr
    obtain ⟨t, x⟩ := c
    have h := Choreo.eval_bind (S.roundWith .plain n W (t, x)) (S.sumcheckWith .plain n W) o
      (⟨g, r, ⟨⟩⟩ : OracleTranscript (roundProtocolSpec R deg)) tr
    rw [eval_roundWith] at h
    exact (congrArg (fun e => e.2) h).trans
      (ih (evaluate R deg g r, S.fixStmt r x) ((S.fixOracle r).f o) tr)

/-- **The output statement of the weighted loop with the plain codec.** On every transcript `tr`,
also a rejected one, the public part of the output statement from `(t, x)` is `S.fixStmts r x`,
where `r = sumcheckChallenges R deg n tr` lists the challenges in draw order. -/
theorem eval_sumcheckWith_stmt (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg n)) :
    ((S.sumcheckWith .plain n W c).eval o tr).2.1.2 =
      S.fixStmts (sumcheckChallenges R deg n tr) c.2 :=
  congrArg (fun e => e.1.2) (S.eval_sumcheckWith_output n W c o tr)

/-- **The output oracle data of the weighted loop with the plain codec.** On every transcript
`tr`, also a rejected one, the loop sends the input oracle data `o` to `(S.fixOracles r).f o`,
where `r = sumcheckChallenges R deg n tr` lists the challenges in draw order. -/
theorem eval_sumcheckWith_data (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg n)) :
    ((S.sumcheckWith .plain n W c).eval o tr).2.2 =
      (S.fixOracles (sumcheckChallenges R deg n tr)).f o :=
  congrArg (fun e => e.2) (S.eval_sumcheckWith_output n W c o tr)

/-- **The target of the output claim of the weighted loop with the plain codec.** On every
transcript `tr`, also a rejected one, the target of the output claim from `(t, x)` is
`sumcheckTarget R deg n t tr`: `t` with no rounds, and the last message at the last challenge
after `n + 1` rounds (`sumcheckTarget_succ`). -/
theorem eval_sumcheckWith_target (n : ℕ) (W : Type) (c : R × S.Stmt n)
    (o : (S.Oracle n).Data) (tr : OracleTranscript (sumcheckProtocolSpec R deg n)) :
    ((S.sumcheckWith .plain n W c).eval o tr).2.1.1 = sumcheckTarget R deg n c.1 tr :=
  congrArg (fun e => e.1.1) (S.eval_sumcheckWith_output n W c o tr)

/-- **The checks of the weighted loop with the plain codec.** On every transcript `tr`, also a
rejected one, the loop from the claim `(t, x)` makes one `"sum"` check per round, in the order of
the rounds. Round `i` checks its message `gᵢ` against the weights of the variable `i` of the input
statement, `∑ j, S.weight x i j · gᵢ(S.grid j)`, and the target of round `i`: `t` for the first
round (`sumcheckRoundTargets_zero`), and `gᵢ₋₁(rᵢ₋₁)` after it (`sumcheckRoundTargets_succ`).
The tail-weight law `weight_fixStmt` gives the weights of variable `i` from those of round `i`'s
own statement. -/
theorem eval_sumcheckWith_checks (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (sumcheckProtocolSpec R deg n)) :
    ((S.sumcheckWith .plain n W c).eval o tr).1 =
      List.ofFn fun i => ⟨"sum", decide
        (∑ j, S.weight c.2 i j * evaluate R deg (sumcheckMessages R deg n tr i) (S.grid j) =
          sumcheckRoundTargets R deg n c.1 tr i)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨g, r, tr⟩ := tr
    obtain ⟨t, x⟩ := c
    have h := Choreo.eval_bind (S.roundWith .plain n W (t, x)) (S.sumcheckWith .plain n W) o
      (⟨g, r, ⟨⟩⟩ : OracleTranscript (roundProtocolSpec R deg)) tr
    rw [eval_roundWith] at h
    refine (congrArg (fun e => e.1) h).trans ?_
    rw [List.ofFn_succ]
    refine congrArg (List.cons _)
      ((ih (evaluate R deg g r, S.fixStmt r x) ((S.fixOracle r).f o) tr).trans ?_)
    simp only [S.weight_fixStmt]
    rfl

/-- When decoding determines the rule at every round, every transcript passes all round
checks. This says nothing about the truth of the final claim. -/
theorem eval_sumcheckWith_checks_of_determines (n : ℕ) (W : Type)
    (c : R × S.Stmt n) (o : (S.Oracle n).Data) (tr : OracleTranscript (C.sumcheckProtocolSpec n))
    (hC : ∀ (k : Fin n) (x : S.Stmt (k.val + 1)), C.Determines (S.rule x)) :
    ∀ chk ∈ ((S.sumcheckWith C n W c).eval o tr).1, chk.holds = true := by
  induction n with
  | zero => exact fun _ h ↦ (List.not_mem_nil h).elim
  | succ n ih =>
    obtain ⟨msg, r, tr⟩ := tr
    obtain ⟨t, x⟩ := c
    have h := Choreo.eval_bind (S.roundWith C n W (t, x)) (S.sumcheckWith C n W) o
      (⟨msg, r, ⟨⟩⟩ : OracleTranscript C.roundProtocolSpec) tr
    rw [show ((S.sumcheckWith C (n + 1) W (t, x)).eval o ⟨msg, r, tr⟩).1 = _ from
      congrArg Prod.fst h]
    simp only [S.check_roundWith_of_determines C n W t x (hC (Fin.last n) x) o msg r,
      List.singleton_append, List.forall_mem_cons]
    exact ⟨trivial, ih _ _ tr (fun k ↦ hC k.castSucc)⟩

/-- For a codec that determines every round rule, valid acceptance is equivalent to the
final claim on the decoded transcript belonging to the output language. -/
theorem validAcceptance_sumcheckWith_iff_of_determines (n : ℕ) (c : R × S.Stmt n)
    (o : (S.Oracle n).Data) (tr : OracleTranscript (C.sumcheckProtocolSpec n))
    (hC : ∀ (k : Fin n) (x : S.Stmt (k.val + 1)), C.Determines (S.rule x)) :
    (Choreo.oracleVerifier (S.sumcheckWith C n)).validAcceptance (c, o) tr (S.language 0) ↔
      let full := S.decodeTranscript C n c tr
      let r := sumcheckChallenges R deg n full
      ((sumcheckTarget R deg n c.1 full, S.fixStmts r c.2), (S.fixOracles r).f o) ∈
        S.language 0 := by
  rw [Choreo.oracleVerifier_validAcceptance_iff,
    and_iff_right (S.eval_sumcheckWith_checks_of_determines C n Unit c o tr hC),
    S.eval_sumcheckWith, S.eval_sumcheckWith_output]

/-! ### Completeness -/

/-- The weighted loop of no rounds passes every claim, its oracle data and the prover's state on
unchanged, and the verifier accepts it. -/
theorem sumcheckWith_zero_perfectlyComplete {W : Type}
    (rel : Set (((R × S.Stmt 0) × (S.Oracle 0).Data) × W)) :
    Choreo.PerfectlyComplete (S.sumcheckWith C 0 W) rel rel :=
  S.toSummand.sumcheck_zero_perfectlyComplete S.grid rel

/-- **Perfect completeness of the weighted loop with a codec**, when the codec is lawful for the
rule of every statement at the levels `k + 1` with `k < n` that the loop runs, for every type `W`
of prover state and every invariant `inv` that fixing a variable keeps. Each round is perfectly
complete (`roundWith_perfectlyComplete`), and `Choreo.PerfectlyComplete.repeatDown` composes the
rounds. -/
theorem sumcheckWith_perfectlyComplete (n : ℕ)
    (hC : ∀ (k : Fin n) (x : S.Stmt (k.val + 1)), C.Lawful (S.rule x)) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.sumcheckWith C n W) (S.relation inv n) (S.relation inv 0) :=
  Choreo.PerfectlyComplete.repeatDown (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => W) (p := fun _ => C.roundProtocolSpec) n (S.relation inv)
    (fun k => S.roundWith_perfectlyComplete C k (hC k) inv hinv)
    (S.sumcheckWith_zero_perfectlyComplete C (S.relation inv 0))

/-- **Completeness of the weighted loop with a codec as an oracle reduction**, when the codec is
lawful for the rules of the rounds the loop runs, with error `0` for every challenge oracle
`oracle` (`sumcheckWith_perfectlyComplete`). -/
theorem sumcheckWith_completeness (n : ℕ)
    (hC : ∀ (k : Fin n) (x : S.Stmt (k.val + 1)), C.Lawful (S.rule x)) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (C.sumcheckProtocolSpec n))) :
    (Choreo.oracleReduction (S.sumcheckWith C n W)).completenessWithOracle oracle
      (S.relation inv n) (S.relation inv 0) 0 :=
  (S.sumcheckWith_perfectlyComplete C n hC inv hinv).completeness oracle

end Loop

/-! ### Soundness -/

section Soundness

/-- The weighted loop of no rounds is round-by-round sound from the final weighted language to
itself, with error `0`: it has no challenges and outputs its input claim. It needs no assumption on
`R` beyond `Nontrivial R`, which the script needs. -/
theorem sumcheckWith_zero_rbrSoundness [Nontrivial R] :
    (Choreo.oracleVerifier (S.sumcheckWith C 0)).rbrSoundness (S.language 0) (S.language 0)
      (fun _ => 0) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun x hx => ?_
  refine .done fun _ hacc => hx ?_
  exact ((Choreo.oracleVerifier_validAcceptance_iff _ x.1 x.2 _ _).mp hacc).2

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round soundness of the weighted loop with a codec**, with the error
`C.sumcheckRbrError n`, which is at most `deg / |R|` at every challenge
(`Codec.sumcheckRbrError_le`), for every codec, when `R` is a finite commutative semiring
satisfying `IsDomain R` and the challenges are uniform. Each round is round-by-round sound
(`roundWith_rbrSoundness`), and `Choreo.rbrSoundness_repeatDown` composes the rounds. -/
theorem sumcheckWith_rbrSoundness (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWith C n)).rbrSoundness (S.language n) (S.language 0)
      (C.sumcheckRbrError n) :=
  Choreo.rbrSoundness_repeatDown (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => Unit) (p := fun _ => C.roundProtocolSpec) n (fun k => S.roundWith C k)
    (S.sumcheckWith C 0) S.language _ (fun k => S.roundWith_rbrSoundness C k)
    (S.sumcheckWith_zero_rbrSoundness C)

/-- **Soundness of the weighted loop with a codec**, with error `n * deg / |R|`, for every codec,
when `R` is a finite commutative semiring satisfying `IsDomain R` and the challenges are uniform:
on a false weighted claim with `n` variables left, every prover makes the verifier output a true
final claim with probability at most `n * deg / |R|`. The errors of `sumcheckWith_rbrSoundness`
sum to this bound along every path (`Codec.sum_challengeNodesOn_sumcheckRbrError_le`). -/
theorem sumcheckWith_nonAdaptiveSoundness (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWith C n)).nonAdaptiveSoundness
      (S.language n)
      (S.language 0) ((n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le (S.sumcheckWith_rbrSoundness C n)
    (C.sum_challengeNodesOn_sumcheckRbrError_le n)

/-- **Round-by-round knowledge soundness of the weighted loop with a codec**, with witness `Unit`
and the errors of `sumcheckWith_rbrSoundness`, for every codec. Each round is round-by-round
knowledge sound by `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`, and
`Choreo.rbrKnowledgeSoundness_repeatDown` composes the rounds. -/
theorem sumcheckWith_rbrKnowledgeSoundness (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWith C n)).rbrKnowledgeSoundness
      (S.language n).unitRelation (S.language 0).unitRelation
      (C.sumcheckRbrError n) :=
  Choreo.rbrKnowledgeSoundness_repeatDown (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => Unit) (p := fun _ => C.roundProtocolSpec) (Wit := fun _ => Unit) n
    (fun k => S.roundWith C k) (S.sumcheckWith C 0) (fun k => (S.language k).unitRelation) _
    (fun k => Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing (S.roundWith_rbrSoundness C k))
    (Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing (S.sumcheckWith_zero_rbrSoundness C))

end Soundness

end Sumcheck.WeightedSummand
