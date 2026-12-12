/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.CodecRound
public import ArkLib.ProofSystem.Sumcheck.Relative.Loop

/-!
# The `n`-round relative Sum-check with a codec

`S.sumcheckWith D C n W` is the loop `S.sumcheck D n W` with every round polynomial sent through
the codec `C`. It is a `protocol` block whose body is one `repeat downward` line: it runs
`S.roundWith D C k W` for `k = n - 1, …, 0`. With the plain codec it is today's loop, by
definition (`sumcheckWith_plain`).

```
-- S.sumcheckWith D C n W
protocol
  input c
  repeat downward k < n, statement R × S.Stmt k, oracles S.Oracle k, witness W,
      protocol C.roundProtocolSpec
    run S.roundWith D C k W
  input c, oracles o : S.Oracle 0
  output c, oracles o
```

A codec changes only the wire. `C.decodeTranscript D n t` maps a transcript of the loop with the
codec to a transcript of the plain loop: it decodes each message against the target of its round,
which is `t` for the first round and the previous decoded polynomial at the previous challenge
after it. On every transcript the loop with the codec checks and outputs what the plain loop does
on the decoded transcript (`eval_sumcheckWith`). The read-back theorems of the plain loop
(`eval_sumcheck_out`, `eval_sumcheck_checks` and the others) then describe the loop with a codec.

Security follows from the one-round theorems through the theorems about `Choreo.repeatDown`, as
for the plain loop. The loop is perfectly complete when the codec is lawful for the grid rule
(`sumcheckWith_perfectlyComplete`). It is round-by-round sound with error `deg / |R|` at every
challenge, and sound with error `n * deg / |R|`, for every codec (`sumcheckWith_rbrSoundness`,
`sumcheckWith_soundness`).

## Main definitions

* `Sumcheck.Relative.Codec.sumcheckProtocolSpec`: the protocol of the loop with the codec `C`, `n`
  copies of `C.roundProtocolSpec`.
* `Sumcheck.Relative.Codec.sumcheckRbrError`: the round-by-round error of the loop, `deg / |R|`
  at the challenge of every round.
* `Sumcheck.Relative.Codec.decodeTranscript`: the transcript of the plain loop that a transcript
  with the codec decodes to.
* `Sumcheck.Relative.Summand.sumcheckWith`: the loop with the codec `C` as a `Choreo` script.

## Main results

* `Sumcheck.Relative.Summand.sumcheckWith_plain`: with the plain codec, the loop is
  `S.sumcheck D n W`.
* `Sumcheck.Relative.Summand.eval_sumcheckWith`: the loop with a codec checks and outputs what
  the plain loop does on the decoded transcript.
* `Sumcheck.Relative.Summand.sumcheckWith_perfectlyComplete`,
  `Sumcheck.Relative.Summand.sumcheckWith_completeness`: the loop is perfectly complete when the
  codec is lawful for the grid rule.
* `Sumcheck.Relative.Summand.sumcheckWith_rbrSoundness`: round-by-round soundness with error
  `deg / |R|` at every challenge, for every codec.
* `Sumcheck.Relative.Summand.sumcheckWith_soundness`: soundness with error `n * deg / |R|`.
* `Sumcheck.Relative.Summand.sumcheckWith_rbrKnowledgeSoundness`: round-by-round knowledge
  soundness with witness `Unit`.
-/

@[expose] public section

namespace Sumcheck.Relative

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly CompPoly Interactive Interaction OracleComp PFunctor FreeM
open Sumcheck.Impl.Representation (Message evaluate)

namespace Codec

variable {R : Type} [CommSemiring R] {deg : ℕ} (C : Codec R deg)

/-- **The protocol of the `n`-round loop with the codec `C`**: `n` copies of `C.roundProtocolSpec`,
in the order of `Choreo.repeatDownProtocolSpec`, with no moves after them. With the plain codec it is
`sumcheckProtocolSpec R deg n`, by definition. -/
abbrev sumcheckProtocolSpec (n : ℕ) : OracleProtocolSpec :=
  Choreo.repeatDownProtocolSpec (fun _ => C.roundProtocolSpec) n OracleProtocolSpec.done

/-- **The transcript of the plain loop that a transcript with the codec decodes to**, from the
input target `t`. The first message decodes against `t` to the polynomial
`g = C.decode (Rule.grid D) t msg`. Each later message decodes against the target that the round
before it passes on, the previous decoded polynomial at the previous challenge. The challenges
stay as they are. -/
def decodeTranscript {d : ℕ} (D : Fin d → R) :
    (n : ℕ) → R → OracleTranscript (C.sumcheckProtocolSpec n) →
      OracleTranscript (Relative.sumcheckProtocolSpec R deg n)
  | 0, _, tr => tr
  | n + 1, t, ⟨msg, r, tr⟩ =>
    let g := C.decode (Rule.grid D) t msg
    ⟨g, r, decodeTranscript D n (evaluate R deg g r) tr⟩

/-- Every path of one round with a codec meets its one challenge: the sum of a constant `e` over
the challenges on a path is at most `e`. -/
theorem sum_challengeNodesOn_roundProtocolSpec_le (e : ℝ≥0∞) (path : Path C.roundProtocolSpec) :
    ∑ c ∈ challengeNodesOn oracleRoles C.roundProtocolSpec path, (fun _ => e) c ≤ e := by
  rcases path with ⟨_, _, ⟨⟩⟩
  rw [sum_challengeNodesOn_sender (h := rfl), sum_challengeNodesOn_receiver (h := rfl),
    challengeNodesOn_pure, Finset.sum_empty, add_zero]

variable [Fintype R]

/-- **The round-by-round error of the loop with the codec `C`**: `deg / |R|` at the challenge of
every round. It is `sumcheckRbrError` over the protocol `C.sumcheckProtocolSpec n`, and it is
noncomputable only because the error is a real number. -/
noncomputable def sumcheckRbrError (n : ℕ) :
    ChallengeNode oracleRoles (C.sumcheckProtocolSpec n) → ℝ≥0∞ :=
  Choreo.repeatDownNodes (M := fun _ => ℝ≥0∞) n OracleProtocolSpec.done
    (fun _ _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) fun _ => 0

/-- With the plain codec, the error of the loop is `sumcheckRbrError R deg n`. -/
theorem sumcheckRbrError_plain (n : ℕ) :
    (plain : Codec R deg).sumcheckRbrError n = Relative.sumcheckRbrError R deg n :=
  rfl

/-- The round-by-round error of the loop with a codec is at most `deg / |R|` at every
challenge. -/
theorem sumcheckRbrError_le (n : ℕ) (c : ChallengeNode oracleRoles (C.sumcheckProtocolSpec n)) :
    C.sumcheckRbrError n c ≤ (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) :=
  Choreo.repeatDownNodes_le n _ _ _ (fun _ _ => le_rfl) (fun _ => bot_le) c

/-- **The error along a path of the loop with a codec.** Every path meets the `n` challenges of
the rounds once each, and the errors along it sum to at most `n * deg / |R|`. -/
theorem sum_challengeNodesOn_sumcheckRbrError_le (n : ℕ) (path : Path (C.sumcheckProtocolSpec n)) :
    ∑ c ∈ challengeNodesOn oracleRoles (C.sumcheckProtocolSpec n) path, C.sumcheckRbrError n c ≤
      (n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  refine (Choreo.sum_challengeNodesOn_repeatDownNodes_le n OracleProtocolSpec.done _ _
    (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) 0
    (fun _ => C.sum_challengeNodesOn_roundProtocolSpec_le _)
    (fun path => by rcases path with ⟨⟩; simp) path).trans_eq ?_
  simp [nsmul_eq_mul]

end Codec

namespace Summand

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} (S : Summand R deg)
  {d : ℕ} (D : Fin d → R) (C : Codec R deg)

section Loop

variable [Nontrivial R]

/-- **The `n`-round relative Sum-check over the summand `S` with the codec `C`**, from claims with
`n` variables left to claims with none. It runs `S.roundWith D C k W` for `k = n - 1, …, 0`, and
each round draws its challenge from `R`. The prover's private state has type `W`, which defaults
to `Unit`, and every round passes it on. As in `S.sumcheck`, the lines after the loop pass the
final claim and its oracles on unchanged: the loop does not check the final claim. -/
def sumcheckWith (n : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt n) (S.Oracle n) (R × S.Stmt 0) (S.Oracle 0)
      (C.sumcheckProtocolSpec n) W W :=
  protocol
    input c
    repeat downward k < n, statement R × S.Stmt k, oracles S.Oracle k, witness W,
        protocol C.roundProtocolSpec
      run S.roundWith D C k W
    input c, oracles o : S.Oracle 0
    output c, oracles o

/-- **With the plain codec, the loop is today's loop**, by definition. -/
theorem sumcheckWith_plain (n : ℕ) (W : Type) : S.sumcheckWith D .plain n W = S.sumcheck D n W :=
  rfl

/-- **The loop with a codec is `Choreo.repeatDown` over the rounds with the codec.** Its tail is
the loop of no rounds, which passes the final claim and its oracles on. -/
theorem sumcheckWith_eq_repeatDown (n : ℕ) (W : Type) :
    S.sumcheckWith D C n W =
      Choreo.repeatDown (T := fun k => R × S.Stmt k) (B := S.Oracle) (W := fun _ => W)
        (p := fun _ => C.roundProtocolSpec) n (fun k => S.roundWith D C k W)
        (S.sumcheckWith D C 0 W) :=
  rfl

/-- **The loop with a codec peels its first round off the front**, by definition. -/
theorem sumcheckWith_succ (n : ℕ) (W : Type) :
    S.sumcheckWith D C (n + 1) W = fun c => (S.roundWith D C n W c).bind (S.sumcheckWith D C n W) :=
  rfl

/-- **The public part of the loop with a codec does not depend on the prover state.** Each round
has the same public part for every `W`, and `Choreo.toPublic_bind` composes the rounds. -/
theorem toPublic_sumcheckWith (n : ℕ) (W : Type) (c : R × S.Stmt n) :
    (S.sumcheckWith D C n W c).toPublic = (S.sumcheckWith D C n Unit c).toPublic := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((S.roundWith D C n W c).bind (S.sumcheckWith D C n W)).toPublic =
      ((S.roundWith D C n Unit c).bind (S.sumcheckWith D C n Unit)).toPublic
    rw [Choreo.toPublic_bind, Choreo.toPublic_bind]
    have h : (fun (_ : Path C.roundProtocolSpec) mid => (S.sumcheckWith D C n W mid).toPublic) =
        fun _ mid => (S.sumcheckWith D C n Unit mid).toPublic :=
      funext fun _ => funext ih
    rw [h]
    rfl

/-- **The verifier of the loop with a codec does not depend on the prover state.** The security
theorems about the verifier of `S.sumcheckWith D C n` therefore hold for the verifier of
`S.sumcheckWith D C n W`. -/
theorem oracleVerifier_sumcheckWith (n : ℕ) (W : Type) :
    Choreo.oracleVerifier (S.sumcheckWith D C n W) =
      Choreo.oracleVerifier (S.sumcheckWith D C n) :=
  Choreo.oracleVerifier_eq_of_toPublic_eq _ _ (S.toPublic_sumcheckWith D C n W)

/-! ### The output of the loop -/

/-- **A codec changes only the wire of the loop.** On every transcript `tr`, also a rejected one,
the loop with the codec `C` from the claim `c` makes the checks and outputs the claim and oracle
data that the plain loop makes on the decoded transcript `C.decodeTranscript D n c.1 tr`. Each
round does so on its decoded message (`eval_roundWith`), and the decoded transcript decodes each
message against the target of its round. With the read-back theorems of the plain loop, such as
`eval_sumcheck_out` and `eval_sumcheck_checks`, this describes the output and the checks of the
loop with a codec. -/
theorem eval_sumcheckWith (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (C.sumcheckProtocolSpec n)) :
    (S.sumcheckWith D C n W c).eval o tr =
      (S.sumcheck D n W c).eval o (C.decodeTranscript D n c.1 tr) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨msg, r, tr⟩ := tr
    obtain ⟨t, x⟩ := c
    have h₁ := Choreo.eval_bind (S.roundWith D C n W (t, x)) (S.sumcheckWith D C n W) o
      (⟨msg, r, ⟨⟩⟩ : OracleTranscript C.roundProtocolSpec) tr
    have h₂ := Choreo.eval_bind (S.round D n W (t, x)) (S.sumcheck D n W) o
      (⟨C.decode (Rule.grid D) t msg, r, ⟨⟩⟩ : OracleTranscript (roundProtocolSpec R deg))
      (C.decodeTranscript D n (evaluate R deg (C.decode (Rule.grid D) t msg) r) tr)
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [eval_roundWith, eval_round]
    exact congrArg (fun e => ([_] ++ e.1, e.2.1, e.2.2))
      (ih (evaluate R deg (C.decode (Rule.grid D) t msg) r, S.fixStmt r x) ((S.fixOracle r).f o)
        tr)

/-! ### Completeness -/

/-- The loop of no rounds with a codec passes every claim, its oracle data and the prover's state
on unchanged, and the verifier accepts it. -/
theorem sumcheckWith_zero_perfectlyComplete {W : Type}
    (rel : Set (((R × S.Stmt 0) × (S.Oracle 0).Data) × W)) :
    Choreo.PerfectlyComplete (S.sumcheckWith D C 0 W) rel rel :=
  S.sumcheck_zero_perfectlyComplete D rel

/-- **Perfect completeness of the loop with a codec**, when the codec is lawful for the grid rule,
for every type `W` of prover state and every invariant `inv` that fixing a variable keeps. Each
round is perfectly complete (`roundWith_perfectlyComplete`), and
`Choreo.PerfectlyComplete.repeatDown` composes the rounds. -/
theorem sumcheckWith_perfectlyComplete (hC : C.Lawful (Rule.grid D)) (n : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv) :
    Choreo.PerfectlyComplete (S.sumcheckWith D C n W) (S.relation D inv n)
      (S.relation D inv 0) :=
  Choreo.PerfectlyComplete.repeatDown (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => W) (p := fun _ => C.roundProtocolSpec) n (S.relation D inv)
    (fun k => S.roundWith_perfectlyComplete D C hC k inv hinv)
    (S.sumcheckWith_zero_perfectlyComplete D C (S.relation D inv 0))

/-- **Completeness of the loop with a codec as an oracle reduction**, when the codec is lawful for
the grid rule, with error `0` for every challenge oracle `oracle`
(`sumcheckWith_perfectlyComplete`). -/
theorem sumcheckWith_completeness (hC : C.Lawful (Rule.grid D)) (n : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariant inv)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (C.sumcheckProtocolSpec n))) :
    (Choreo.oracleReduction (S.sumcheckWith D C n W)).completeness oracle
      (S.relation D inv n) (S.relation D inv 0) 0 :=
  (S.sumcheckWith_perfectlyComplete D C hC n inv hinv).completeness oracle

end Loop

/-! ### Soundness -/

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round soundness of the loop with a codec**, with the error `C.sumcheckRbrError n`,
which is at most `deg / |R|` at every challenge (`Codec.sumcheckRbrError_le`), for every codec, when
`R` is a finite commutative semiring satisfying `IsDomain R` and the challenges are uniform. Each
round is round-by-round sound (`roundWith_rbrSoundness`), and
`Choreo.rbrSoundness_repeatDown_uniform` composes the rounds. -/
theorem sumcheckWith_rbrSoundness (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWith D C n)).rbrSoundness (S.language D n)
      (S.language D 0) ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec n)⟩ (C.sumcheckRbrError n) :=
  Choreo.rbrSoundness_repeatDown_uniform (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => Unit) (p := fun _ => C.roundProtocolSpec) n (fun k => S.roundWith D C k)
    (S.sumcheckWith D C 0) (S.language D) _ (fun k => S.roundWith_rbrSoundness D C k)
    (S.sumcheck_zero_rbrSoundness D)

/-- **Soundness of the loop with a codec**, with error `n * deg / |R|`, for every codec, when `R` is
a finite commutative semiring satisfying `IsDomain R` and the challenges are uniform. The errors of
`sumcheckWith_rbrSoundness` sum to this bound along every path
(`Codec.sum_challengeNodesOn_sumcheckRbrError_le`). -/
theorem sumcheckWith_soundness (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWith D C n)).soundness
      (.ofStateless ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec n)⟩) (S.language D n)
      (S.language D 0) ((n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) :=
  Choreo.soundness_of_rbrSoundness_le (S.sumcheckWith_rbrSoundness D C n)
    (C.sum_challengeNodesOn_sumcheckRbrError_le n)

/-- **Round-by-round knowledge soundness of the loop with a codec**, with witness `Unit` and the
errors of `sumcheckWith_rbrSoundness`, for every codec. Each round is round-by-round knowledge
sound by `Choreo.rbrKnowledgeSoundness_of_rbrSoundness`, and
`Choreo.rbrKnowledgeSoundness_repeatDown_uniform` composes the rounds. -/
theorem sumcheckWith_rbrKnowledgeSoundness (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWith D C n)).rbrKnowledgeSoundnessOfNodes
      (fun c (_ : Unit) => c ∈ S.language D n) (fun _ _ out (_ : Unit) => out ∈ S.language D 0)
      ⟨Choreo.uniformDraw (C.sumcheckProtocolSpec n)⟩ (C.sumcheckRbrError n) :=
  Choreo.rbrKnowledgeSoundness_repeatDown_uniform (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => Unit) (p := fun _ => C.roundProtocolSpec) (Wit := fun _ => Unit) n
    (fun k => S.roundWith D C k) (S.sumcheckWith D C 0) (fun k c _ => c ∈ S.language D k) _
    (fun k => Choreo.rbrKnowledgeSoundness_of_rbrSoundness (S.roundWith_rbrSoundness D C k))
    (Choreo.rbrKnowledgeSoundness_of_rbrSoundness (S.sumcheck_zero_rbrSoundness D))

end Soundness

end Summand

end Sumcheck.Relative
