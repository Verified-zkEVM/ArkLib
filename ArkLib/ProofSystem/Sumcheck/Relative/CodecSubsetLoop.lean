/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.Relative.CodecSubsetRound
public import ArkLib.ProofSystem.Sumcheck.Relative.CodecLoop

/-!
# The `n`-round relative Sum-check with challenges from a subset

`S.sumcheckWithSubset D C ι n W` is the loop `S.sumcheckWith D C n W` with every challenge drawn
from the image of an injection `ι : Ch ↪ R`. It is a `protocol` block whose body is one
`repeat downward` line: it runs `S.roundWithSubset D C ι k W` for `k = n - 1, …, 0`. At `Ch = R`
and `ι = Function.Embedding.refl R` it is `S.sumcheckWith D C n W`, by definition
(`sumcheckWithSubset_refl`).

```
-- S.sumcheckWithSubset D C ι n W
protocol
  input c
  repeat downward k < n, statement R × S.Stmt k, oracles S.Oracle k, witness W,
      protocol C.subsetRoundProtocolSpec Ch
    run S.roundWithSubset D C ι k W
  input c, oracles o : S.Oracle 0
  output c, oracles o
```

The subset changes only the challenges. `C.embedChallenges ι n` maps a transcript of the loop with
challenges in `Ch` to a transcript of `S.sumcheckWith D C n W`: it replaces every challenge `c` by
`ι c`. On every transcript the loop checks and outputs what `S.sumcheckWith D C n W` does on the
mapped transcript (`eval_sumcheckWithSubset`), and so what the plain loop does on the decoded
mapped transcript (`eval_sumcheckWithSubset_eq_sumcheck`).

Security follows from the one-round theorems through the theorems about `Choreo.repeatDown`, as for
`sumcheckWith`. The loop is perfectly complete when the codec is lawful for the grid rule
(`sumcheckWithSubset_perfectlyComplete`). It is round-by-round sound with error `deg / |Ch|` at
every challenge, and sound with error `n * deg / |Ch|`, for every codec
(`sumcheckWithSubset_rbrSoundness`, `sumcheckWithSubset_soundness`).

## Main definitions

* `Sumcheck.Relative.Codec.subsetSumcheckProtocolSpec`: the protocol of the loop with the codec `C`
  and challenges in `Ch`, `n` copies of `C.subsetRoundProtocolSpec Ch`.
* `Sumcheck.Relative.Codec.subsetSumcheckRbrError`: the round-by-round error of the loop,
  `deg / |Ch|` at the challenge of every round.
* `Sumcheck.Relative.Codec.embedChallenges`: the transcript of `sumcheckWith` that a transcript
  with challenges in `Ch` maps to.
* `Sumcheck.Relative.Summand.sumcheckWithSubset`: the loop with the codec `C` and challenges from
  the image of `ι`, as a `Choreo` script.

## Main results

* `Sumcheck.Relative.Summand.sumcheckWithSubset_refl`: at `Ch = R` and the identity, the loop is
  `S.sumcheckWith D C n W`.
* `Sumcheck.Relative.Summand.eval_sumcheckWithSubset`,
  `Sumcheck.Relative.Summand.eval_sumcheckWithSubset_eq_sumcheck`: the loop checks and outputs
  what `sumcheckWith` does on the mapped transcript, and what the plain loop does on the decoded
  mapped transcript.
* `Sumcheck.Relative.Summand.sumcheckWithSubset_perfectlyComplete`,
  `Sumcheck.Relative.Summand.sumcheckWithSubset_completeness`: the loop is perfectly complete when
  the codec is lawful for the grid rule.
* `Sumcheck.Relative.Summand.sumcheckWithSubset_rbrSoundness`: round-by-round soundness with error
  `deg / |Ch|` at every challenge, for every codec.
* `Sumcheck.Relative.Summand.sumcheckWithSubset_soundness`: soundness with error
  `n * deg / |Ch|`.
* `Sumcheck.Relative.Summand.sumcheckWithSubset_rbrKnowledgeSoundness`: round-by-round knowledge
  soundness with witness `Unit`.
-/

@[expose] public section

namespace Sumcheck.Relative

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly CompPoly Interactive Interaction OracleComp PFunctor FreeM
open Sumcheck.Impl.Representation (Message evaluate)

namespace Codec

variable {R : Type} [CommSemiring R] {deg : ℕ} (C : Codec R deg) (Ch : Type)

/-- **The protocol of the `n`-round loop with the codec `C` and challenges in `Ch`**: `n` copies
of `C.subsetRoundProtocolSpec Ch`, in the order of `Choreo.repeatDownProtocolSpec`, with no moves after
them. At `Ch = R` it is `C.sumcheckProtocolSpec n`, by definition
(`Codec.subsetSumcheckProtocolSpec_self`). -/
abbrev subsetSumcheckProtocolSpec (n : ℕ) : OracleProtocolSpec :=
  Choreo.repeatDownProtocolSpec (fun _ => C.subsetRoundProtocolSpec Ch) n OracleProtocolSpec.done

/-- At `Ch = R`, the protocol of the loop with challenges in `Ch` is `C.sumcheckProtocolSpec n`. -/
theorem subsetSumcheckProtocolSpec_self (n : ℕ) :
    C.subsetSumcheckProtocolSpec R n = C.sumcheckProtocolSpec n :=
  rfl

variable {Ch}

/-- **The transcript of `sumcheckWith` that a transcript with challenges in `Ch` maps to**: the
messages stay as they are, and every challenge `c` becomes `ι c`. -/
def embedChallenges (ι : Ch ↪ R) :
    (n : ℕ) → OracleTranscript (C.subsetSumcheckProtocolSpec Ch n) →
      OracleTranscript (C.sumcheckProtocolSpec n)
  | 0, tr => tr
  | n + 1, ⟨msg, c, tr⟩ => ⟨msg, ι c, embedChallenges ι n tr⟩

/-- At `Ch = R` and the identity, mapping the challenges leaves every transcript unchanged. -/
theorem embedChallenges_refl (n : ℕ) (tr : OracleTranscript (C.sumcheckProtocolSpec n)) :
    C.embedChallenges (Function.Embedding.refl R) n tr = tr := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨msg, c, tr⟩ := tr
    exact congrArg (fun tr' => (⟨msg, c, tr'⟩ : OracleTranscript (C.sumcheckProtocolSpec (n + 1))))
      (ih tr)

/-- Every path of one round with challenges in `Ch` meets its one challenge: the sum of a constant
`e` over the challenges on a path is at most `e`. -/
theorem sum_challengeNodesOn_subsetRoundProtocolSpec_le (e : ℝ≥0∞)
    (path : Path (C.subsetRoundProtocolSpec Ch)) :
    ∑ c ∈ challengeNodesOn oracleRoles (C.subsetRoundProtocolSpec Ch) path, (fun _ => e) c ≤ e := by
  rcases path with ⟨_, _, ⟨⟩⟩
  rw [sum_challengeNodesOn_sender (h := rfl), sum_challengeNodesOn_receiver (h := rfl),
    challengeNodesOn_pure, Finset.sum_empty, add_zero]

variable (Ch) [Fintype Ch]

/-- **The round-by-round error of the loop with the codec `C` and challenges in `Ch`**:
`deg / |Ch|` at the challenge of every round. It is noncomputable only because the error is a real
number. -/
noncomputable def subsetSumcheckRbrError (n : ℕ) :
    ChallengeNode oracleRoles (C.subsetSumcheckProtocolSpec Ch n) → ℝ≥0∞ :=
  Choreo.repeatDownNodes (M := fun _ => ℝ≥0∞) n OracleProtocolSpec.done
    (fun _ _ => (((deg : ℝ≥0) / Fintype.card Ch : ℝ≥0) : ℝ≥0∞)) fun _ => 0

/-- At `Ch = R`, the error of the loop with challenges in `Ch` is `C.sumcheckRbrError n`. -/
theorem subsetSumcheckRbrError_self [Fintype R] (n : ℕ) :
    C.subsetSumcheckRbrError R n = C.sumcheckRbrError n :=
  rfl

/-- The round-by-round error of the loop with challenges in `Ch` is at most `deg / |Ch|` at every
challenge. -/
theorem subsetSumcheckRbrError_le (n : ℕ)
    (c : ChallengeNode oracleRoles (C.subsetSumcheckProtocolSpec Ch n)) :
    C.subsetSumcheckRbrError Ch n c ≤ (((deg : ℝ≥0) / Fintype.card Ch : ℝ≥0) : ℝ≥0∞) :=
  Choreo.repeatDownNodes_le n _ _ _ (fun _ _ => le_rfl) (fun _ => bot_le) c

/-- **The error along a path of the loop with challenges in `Ch`.** Every path meets the `n`
challenges of the rounds once each, and the errors along it sum to at most `n * deg / |Ch|`. -/
theorem sum_challengeNodesOn_subsetSumcheckRbrError_le (n : ℕ)
    (path : Path (C.subsetSumcheckProtocolSpec Ch n)) :
    ∑ c ∈ challengeNodesOn oracleRoles (C.subsetSumcheckProtocolSpec Ch n) path,
        C.subsetSumcheckRbrError Ch n c ≤
      (n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card Ch : ℝ≥0) : ℝ≥0∞) := by
  refine (Choreo.sum_challengeNodesOn_repeatDownNodes_le n OracleProtocolSpec.done _ _
    (fun _ => (((deg : ℝ≥0) / Fintype.card Ch : ℝ≥0) : ℝ≥0∞)) 0
    (fun _ => C.sum_challengeNodesOn_subsetRoundProtocolSpec_le _)
    (fun path => by rcases path with ⟨⟩; simp) path).trans_eq ?_
  simp [nsmul_eq_mul]

end Codec

namespace Summand

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} (S : Summand R deg)
  {d : ℕ} (D : Fin d → R) (C : Codec R deg) {Ch : Type} (ι : Ch ↪ R)

section Loop

variable [Nontrivial R]

/-- **The `n`-round relative Sum-check over the summand `S` with the codec `C` and challenges from
the image of `ι : Ch ↪ R`**, from claims with `n` variables left to claims with none. It runs
`S.roundWithSubset D C ι k W` for `k = n - 1, …, 0`, and each round draws its challenge `c` from
`Ch` and uses `ι c`. The prover's private state has type `W`, which defaults to `Unit`, and every
round passes it on. As in `S.sumcheckWith`, the lines after the loop pass the final claim and its
oracles on unchanged: the loop does not check the final claim. -/
def sumcheckWithSubset (n : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt n) (S.Oracle n) (R × S.Stmt 0) (S.Oracle 0)
      (C.subsetSumcheckProtocolSpec Ch n) W W :=
  protocol
    input c
    repeat downward k < n, statement R × S.Stmt k, oracles S.Oracle k, witness W,
        protocol C.subsetRoundProtocolSpec Ch
      run S.roundWithSubset D C ι k W
    input c, oracles o : S.Oracle 0
    output c, oracles o

/-- **With challenges from all of `R`, the loop is `sumcheckWith`**, by definition. -/
theorem sumcheckWithSubset_refl (n : ℕ) (W : Type) :
    S.sumcheckWithSubset D C (Function.Embedding.refl R) n W = S.sumcheckWith D C n W :=
  rfl

/-- **The loop with challenges from a subset is `Choreo.repeatDown` over its rounds.** Its tail is
the loop of no rounds, which passes the final claim and its oracles on. -/
theorem sumcheckWithSubset_eq_repeatDown (n : ℕ) (W : Type) :
    S.sumcheckWithSubset D C ι n W =
      Choreo.repeatDown (T := fun k => R × S.Stmt k) (B := S.Oracle) (W := fun _ => W)
        (p := fun _ => C.subsetRoundProtocolSpec Ch) n (fun k => S.roundWithSubset D C ι k W)
        (S.sumcheckWithSubset D C ι 0 W) :=
  rfl

/-- **The loop with challenges from a subset peels its first round off the front**, by
definition. -/
theorem sumcheckWithSubset_succ (n : ℕ) (W : Type) :
    S.sumcheckWithSubset D C ι (n + 1) W =
      fun c => (S.roundWithSubset D C ι n W c).bind (S.sumcheckWithSubset D C ι n W) :=
  rfl

/-- **The public part of the loop with challenges from a subset does not depend on the prover
state.** Each round has the same public part for every `W`, and `Choreo.toPublic_bind` composes
the rounds. -/
theorem toPublic_sumcheckWithSubset (n : ℕ) (W : Type) (c : R × S.Stmt n) :
    (S.sumcheckWithSubset D C ι n W c).toPublic =
      (S.sumcheckWithSubset D C ι n Unit c).toPublic := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((S.roundWithSubset D C ι n W c).bind (S.sumcheckWithSubset D C ι n W)).toPublic =
      ((S.roundWithSubset D C ι n Unit c).bind (S.sumcheckWithSubset D C ι n Unit)).toPublic
    rw [Choreo.toPublic_bind, Choreo.toPublic_bind]
    have h : (fun (_ : Path (C.subsetRoundProtocolSpec Ch)) mid =>
          (S.sumcheckWithSubset D C ι n W mid).toPublic) =
        fun _ mid => (S.sumcheckWithSubset D C ι n Unit mid).toPublic :=
      funext fun _ => funext ih
    rw [h]
    rfl

/-- **The verifier of the loop with challenges from a subset does not depend on the prover
state.** The security theorems about the verifier of `S.sumcheckWithSubset D C ι n` therefore hold
for the verifier of `S.sumcheckWithSubset D C ι n W`. -/
theorem oracleVerifier_sumcheckWithSubset (n : ℕ) (W : Type) :
    Choreo.oracleVerifier (S.sumcheckWithSubset D C ι n W) =
      Choreo.oracleVerifier (S.sumcheckWithSubset D C ι n) :=
  Choreo.oracleVerifier_eq_of_toPublic_eq _ _ (S.toPublic_sumcheckWithSubset D C ι n W)

/-! ### The output of the loop -/

/-- **A subset changes only the challenges of the loop.** On every transcript `tr`, also a
rejected one, the loop with challenges from the image of `ι` makes the checks and outputs the
claim and oracle data that `S.sumcheckWith D C n W` makes on `C.embedChallenges ι n tr`, the
transcript with every challenge `c` replaced by `ι c`. Each round does so at its challenge
(`eval_roundWithSubset`). -/
theorem eval_sumcheckWithSubset (n : ℕ) (W : Type) (c : R × S.Stmt n) (o : (S.Oracle n).Data)
    (tr : OracleTranscript (C.subsetSumcheckProtocolSpec Ch n)) :
    (S.sumcheckWithSubset D C ι n W c).eval o tr =
      (S.sumcheckWith D C n W c).eval o (C.embedChallenges ι n tr) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨msg, ch, tr⟩ := tr
    obtain ⟨t, x⟩ := c
    have h₁ := Choreo.eval_bind (S.roundWithSubset D C ι n W (t, x))
      (S.sumcheckWithSubset D C ι n W) o
      (⟨msg, ch, ⟨⟩⟩ : OracleTranscript (C.subsetRoundProtocolSpec Ch)) tr
    have h₂ := Choreo.eval_bind (S.roundWith D C n W (t, x)) (S.sumcheckWith D C n W) o
      (⟨msg, ι ch, ⟨⟩⟩ : OracleTranscript C.roundProtocolSpec) (C.embedChallenges ι n tr)
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [eval_roundWithSubset]
    exact congrArg (fun e => ([_] ++ e.1, e.2.1, e.2.2))
      (ih (evaluate R deg (C.decode (Rule.grid D) t msg) (ι ch), S.fixStmt (ι ch) x)
        ((S.fixOracle (ι ch)).f o) tr)

/-- **The loop with challenges from a subset reads back as the plain loop.** On every transcript
`tr`, the loop makes the checks and outputs the claim and oracle data that `S.sumcheck D n W`
makes on the transcript that maps every challenge `c` to `ι c` and decodes every message against
the target of its round (`eval_sumcheckWithSubset`, `eval_sumcheckWith`). The read-back theorems
of the plain loop, such as `eval_sumcheck_out` and `eval_sumcheck_checks`, then describe this
loop. -/
theorem eval_sumcheckWithSubset_eq_sumcheck (n : ℕ) (W : Type) (c : R × S.Stmt n)
    (o : (S.Oracle n).Data) (tr : OracleTranscript (C.subsetSumcheckProtocolSpec Ch n)) :
    (S.sumcheckWithSubset D C ι n W c).eval o tr =
      (S.sumcheck D n W c).eval o (C.decodeTranscript D n c.1 (C.embedChallenges ι n tr)) :=
  (S.eval_sumcheckWithSubset D C ι n W c o tr).trans
    (S.eval_sumcheckWith D C n W c o (C.embedChallenges ι n tr))

/-! ### Completeness -/

/-- The loop of no rounds with challenges from a subset passes every claim, its oracle data and
the prover's state on unchanged, and the verifier accepts it. -/
theorem sumcheckWithSubset_zero_perfectlyComplete {W : Type}
    (rel : Set (((R × S.Stmt 0) × (S.Oracle 0).Data) × W)) :
    Choreo.PerfectlyComplete (S.sumcheckWithSubset D C ι 0 W) rel rel :=
  S.sumcheck_zero_perfectlyComplete D rel

/-- **Perfect completeness of the loop with challenges from a subset**, when the codec is lawful
for the grid rule, for every challenge type, every type `W` of prover state and every invariant
`inv` that fixing a variable at the points of the image of `ι` keeps (`IsFixInvariantOn`). Each
round is perfectly complete (`roundWithSubset_perfectlyComplete`), and
`Choreo.PerfectlyComplete.repeatDown` composes the rounds. -/
theorem sumcheckWithSubset_perfectlyComplete (hC : C.Lawful (Rule.grid D)) (n : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariantOn ι inv) :
    Choreo.PerfectlyComplete (S.sumcheckWithSubset D C ι n W) (S.relation D inv n)
      (S.relation D inv 0) :=
  Choreo.PerfectlyComplete.repeatDown (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => W) (p := fun _ => C.subsetRoundProtocolSpec Ch) n (S.relation D inv)
    (fun k => S.roundWithSubset_perfectlyComplete D C ι hC k inv hinv)
    (S.sumcheckWithSubset_zero_perfectlyComplete D C ι (S.relation D inv 0))

/-- **Completeness of the loop with challenges from a subset as an oracle reduction**, when the
codec is lawful for the grid rule, with error `0` for every challenge oracle `oracle`
(`sumcheckWithSubset_perfectlyComplete`). -/
theorem sumcheckWithSubset_completeness (hC : C.Lawful (Rule.grid D)) (n : ℕ) {W : Type}
    (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (hinv : S.IsFixInvariantOn ι inv)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (C.subsetSumcheckProtocolSpec Ch n))) :
    (Choreo.oracleReduction (S.sumcheckWithSubset D C ι n W)).completeness oracle
      (S.relation D inv n) (S.relation D inv 0) 0 :=
  (S.sumcheckWithSubset_perfectlyComplete D C ι hC n inv hinv).completeness oracle

end Loop

/-! ### Soundness -/

section Soundness

variable [IsDomain R] [Finite R] [Fintype Ch] [SampleableType Ch]

/-- **Round-by-round soundness of the loop with challenges from a subset**, with the error
`C.subsetSumcheckRbrError Ch n`, which is at most `deg / |Ch|` at every challenge
(`Codec.subsetSumcheckRbrError_le`), for every codec, when `R` is a finite commutative semiring
satisfying `IsDomain R` and the challenges `c : Ch` are uniform. Each round is round-by-round sound
(`roundWithSubset_rbrSoundness`), and `Choreo.rbrSoundness_repeatDown_uniform` composes the
rounds. -/
theorem sumcheckWithSubset_rbrSoundness (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWithSubset D C ι n)).rbrSoundness (S.language D n)
      (S.language D 0) ⟨Choreo.uniformDraw (C.subsetSumcheckProtocolSpec Ch n)⟩
      (C.subsetSumcheckRbrError Ch n) :=
  Choreo.rbrSoundness_repeatDown_uniform (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => Unit) (p := fun _ => C.subsetRoundProtocolSpec Ch) n
    (fun k => S.roundWithSubset D C ι k) (S.sumcheckWithSubset D C ι 0) (S.language D) _
    (fun k => S.roundWithSubset_rbrSoundness D C ι k) (S.sumcheck_zero_rbrSoundness D)

/-- **Soundness of the loop with challenges from a subset**, with error `n * deg / |Ch|`, for
every codec, when `R` is a finite commutative semiring satisfying `IsDomain R` and the challenges
`c : Ch` are uniform. The errors of `sumcheckWithSubset_rbrSoundness` sum to this bound along
every path (`Codec.sum_challengeNodesOn_subsetSumcheckRbrError_le`). -/
theorem sumcheckWithSubset_soundness (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWithSubset D C ι n)).soundness
      (.ofStateless ⟨Choreo.uniformDraw (C.subsetSumcheckProtocolSpec Ch n)⟩) (S.language D n)
      (S.language D 0) ((n : ℝ≥0∞) * (((deg : ℝ≥0) / Fintype.card Ch : ℝ≥0) : ℝ≥0∞)) :=
  Choreo.soundness_of_rbrSoundness_le (S.sumcheckWithSubset_rbrSoundness D C ι n)
    (C.sum_challengeNodesOn_subsetSumcheckRbrError_le Ch n)

/-- **Round-by-round knowledge soundness of the loop with challenges from a subset**, with witness
`Unit` and the errors of `sumcheckWithSubset_rbrSoundness`, for every codec. Each round is
round-by-round knowledge sound by `Choreo.rbrKnowledgeSoundness_of_rbrSoundness`, and
`Choreo.rbrKnowledgeSoundness_repeatDown_uniform` composes the rounds. -/
theorem sumcheckWithSubset_rbrKnowledgeSoundness (n : ℕ) :
    (Choreo.oracleVerifier (S.sumcheckWithSubset D C ι n)).rbrKnowledgeSoundnessOfNodes
      (fun c (_ : Unit) => c ∈ S.language D n) (fun _ _ out (_ : Unit) => out ∈ S.language D 0)
      ⟨Choreo.uniformDraw (C.subsetSumcheckProtocolSpec Ch n)⟩ (C.subsetSumcheckRbrError Ch n) :=
  Choreo.rbrKnowledgeSoundness_repeatDown_uniform (T := fun k => R × S.Stmt k) (B := S.Oracle)
    (W := fun _ => Unit) (p := fun _ => C.subsetRoundProtocolSpec Ch) (Wit := fun _ => Unit) n
    (fun k => S.roundWithSubset D C ι k) (S.sumcheckWithSubset D C ι 0)
    (fun k c _ => c ∈ S.language D k) _
    (fun k => Choreo.rbrKnowledgeSoundness_of_rbrSoundness (S.roundWithSubset_rbrSoundness D C ι k))
    (Choreo.rbrKnowledgeSoundness_of_rbrSoundness (S.sumcheck_zero_rbrSoundness D))

end Soundness

end Summand

end Sumcheck.Relative
