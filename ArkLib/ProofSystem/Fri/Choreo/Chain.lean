/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Projection
public import ArkLib.Interactive.StageChain.Composed
public import ArkLib.ProofSystem.Fri.Choreo.Rounds

/-!
# The FRI protocol as a stage chain

`Fri.Choreo.chain ω s hs d l` is the whole FRI protocol: the `k` fold rounds `foldRound s i`,
for `i = 0, …, k - 1`, then the final fold `finalFold s d` and the query round
`queryRound ω s hs l`. The proof `hs : ∑ j, s j ≤ n` that the folds fit in the domain is a
precondition of the query round (see `Fri.Choreo.Rounds`). Each round is one stage of a
`StageChain.Composed`, with the verifier `Choreo.oracleVerifier` of its script, an acceptance
certificate, and a uniform challenge sampler.

Stage boundary `i ≤ k` sits after `i` fold rounds. The statement there is the list of the `i`
challenges so far, `Fin i → F`, and the oracles are the history `historySlot F i` of `i + 1`
words. `StageChain.Composed.iterate` places the fold rounds, segment `i` going from boundary `i` to
boundary `i + 1`, in front of the tail `finalFold` and `queryRound`. The whole chain goes from the
empty list of challenges and the input word to the list of all `k + 1` challenges with the final
polynomial, and forwards the history of `k + 1` words.

The stages compose with `StageChain.Composed.cons`. Its output oracle map recomputes the accepted
statement of each stage with the query program of the stage's acceptance certificate, and then
answers the query with the output map of the rest of the chain. The fold rounds and the final fold
use `Choreo.oracleAccepts`, whose program is the stage's decision with the checks skipped. Their
decisions make no oracle queries, and neither do these programs. The decision of the query round
reads the words at every query position. Its certificate `queryAccepts` instead uses that the
query round accepts its input statement, and its program is `pure stmt`. A query to the output
history of the chain therefore makes one query: the fold rounds append their words with
`appendWord`, the final fold and the query round forward their oracles, and no stage's program
queries an oracle.

## Main definitions

* `Fri.Choreo.foldDraw`, `Fri.Choreo.finalDraw`, `Fri.Choreo.queryDraw`: the uniform challenge
  samplers of the three round protocols.
* `Fri.Choreo.queryAccepts`: the acceptance certificate of the query round, whose accepted
  statement is its input statement (`oracleAccepts_out_queryRound`).
* `Fri.Choreo.foldSegment`: fold round `i` in front of a chain from boundary `i + 1`.
* `Fri.Choreo.tail`: the final fold, then the query round.
* `Fri.Choreo.chain`: the whole protocol.
-/

@[expose] public section

namespace Fri.Choreo

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp

variable {F : Type} [Field F] [DecidableEq F]

/-! ### The accepted statement of the query round -/

section QueryAccepts

variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (l : ℕ)

/-- **The query round accepts its input statement.** On every view and every oracle data, the
statement of the acceptance certificate `Choreo.oracleAccepts` of `queryRound ω s hs l` is the
input statement `(α, q)`, as `eval_queryRound` shows on full transcripts. -/
theorem oracleAccepts_out_queryRound (stmt : (Fin (k + 1) → F) × CPolynomial F)
    (v : ViewTranscript (queryProtocol n l))
    (data : (pathBundle (historySlot F k).bundle (queryProtocol n l) v.path).Data) :
    (Choreo.oracleAccepts (queryRound ω s hs l)).out stmt v data = stmt := by
  obtain ⟨α, q⟩ := stmt
  rcases v with ⟨zs, ⟨⟩⟩
  simp only [Choreo.oracleAccepts, Choreo.Public.oracleAccepts, queryRound, withInputOracles,
    Choreo.toPublic, Choreo.Public.compile, VerifierComp.eval_mapBundle,
    VerifierComp.eval_monadBind, VerifierComp.eval_monadPure]

/-- **The acceptance certificate of the query round**, with the query program `pure stmt`. The
query round accepts its input statement (`oracleAccepts_out_queryRound`). A later output map that
recomputes the accepted statement of the query round therefore makes no query, while
`Choreo.oracleAccepts` would rerun the query program, with its reads of the words at every query
position. -/
def queryAccepts : (Choreo.oracleVerifier (queryRound ω s hs l)).Accepts :=
  .ofStatement _ (fun stmt _ => stmt) fun stmt v data t h =>
    ((Choreo.oracleAccepts (queryRound ω s hs l)).accepted stmt v data t h).trans
      (oracleAccepts_out_queryRound ω s hs l stmt v data)

end QueryAccepts

variable [SampleableType F]

/-! ### Uniform challenges -/

variable (F) in
/-- The challenge sampler of a fold round: its one challenge is drawn with `$ᵗ F`. -/
def foldDraw : (c : ChallengeNode oracleRoles (foldProtocol F)) →
    ProbComp (challengeSpec oracleRoles (foldProtocol F) c)
  | ⟨.inl _, _⟩ => $ᵗ F
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

variable (F) in
/-- The challenge sampler of the final fold: its one challenge is drawn with `$ᵗ F`. -/
def finalDraw : (c : ChallengeNode oracleRoles (finalProtocol F)) →
    ProbComp (challengeSpec oracleRoles (finalProtocol F) c)
  | ⟨.inl _, _⟩ => $ᵗ F
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

variable (n) in
/-- The challenge sampler of the query round: the `l` positions are drawn independently and
uniformly, with `$ᵗ (Fin l → Fin (2 ^ n))`. -/
def queryDraw (l : ℕ) : (c : ChallengeNode oracleRoles (queryProtocol n l)) →
    ProbComp (challengeSpec oracleRoles (queryProtocol n l) c)
  | ⟨.inl _, _⟩ => $ᵗ (Fin l → Fin (2 ^ n))
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-! ### The chain -/

variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (l : ℕ)

variable (F k) in
/-- The output statement of FRI: the `k + 1` challenges and the final polynomial. -/
abbrev FinalStatement : Type := (Fin (k + 1) → F) × CPolynomial F

/-- **Fold round `i` as a chain segment**: `foldRound s i` in front of a chain `t` from boundary
`i + 1`, with its challenge drawn by `foldDraw`. -/
def foldSegment (i : Fin k)
    (t : StageChain.Composed (Fin (i.succ : ℕ) → F) (historySlot F i.succ).bundle
      (FinalStatement F k) (historySlot F k).bundle) :
    StageChain.Composed (Fin (i.castSucc : ℕ) → F) (historySlot F i.castSucc).bundle
      (FinalStatement F k) (historySlot F k).bundle :=
  .cons (foldProtocol F) (Choreo.oracleVerifier (foldRound s i)) (foldDraw F)
    (Choreo.oracleAccepts (foldRound s i)) fun _ => t

/-- **The end of FRI**: the final fold `finalFold s d`, then the query round `queryRound ω s hs l`,
with challenges drawn by `finalDraw` and `queryDraw`. The query round's certificate is
`queryAccepts`. -/
def tail :
    StageChain.Composed (Fin k → F) (historySlot F k).bundle (FinalStatement F k)
      (historySlot F k).bundle :=
  .cons (finalProtocol F) (Choreo.oracleVerifier (finalFold s d)) (finalDraw F)
    (Choreo.oracleAccepts (finalFold s d)) fun _ =>
  .cons (queryProtocol n l) (Choreo.oracleVerifier (queryRound ω s hs l)) (queryDraw n l)
    (queryAccepts ω s hs l) fun _ =>
  .nil _

/-- **The FRI protocol**: the fold rounds `foldRound s 0, …, foldRound s (k - 1)`, then the final
fold and the query round (`tail`). It starts from the empty list of challenges and the history
of the input word, and ends with all `k + 1` challenges, the final polynomial and the history of
`k + 1` words. The schedule must fit in the domain, `hs : ∑ j, s j ≤ n`. -/
def chain :
    StageChain.Composed (Fin 0 → F) (historySlot F 0).bundle (FinalStatement F k)
      (historySlot F k).bundle :=
  StageChain.Composed.iterate k (StmtIn := fun i => Fin i → F)
    (B := fun i => (historySlot F i).bundle) (foldSegment s) (tail ω s hs d l)

end Fri.Choreo
