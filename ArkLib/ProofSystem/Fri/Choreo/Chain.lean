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

`Fri.Choreo.chain ω s d l` is the whole FRI protocol: the `k` fold rounds `foldRound s i`, for
`i = 0, …, k - 1`, then the final fold `finalFold s d` and the query round `queryRound ω s l`. Each
round is one stage of a `StageChain.Composed`, with the verifier `Choreo.oracleVerifier` of its
script, its acceptance certificate `Choreo.oracleAccepts`, and a uniform challenge sampler.

Stage boundary `i ≤ k` sits after `i` fold rounds. The statement there is the list of the `i`
challenges so far, `Fin i → F`, and the oracles are the history `historySlot F i` of `i + 1`
words. `StageChain.Composed.iterate` places the fold rounds, segment `i` going from boundary `i` to
boundary `i + 1`, in front of the tail `finalFold` and `queryRound`. The whole chain goes from the
empty list of challenges and the input word to the list of all `k + 1` challenges with the final
polynomial, and forwards the history of `k + 1` words.

The stages compose with `StageChain.Composed.cons`, whose output oracle maps may read the accepted
statement of the stage before. No stage's output map reads it: the fold round appends its word
with `appendWord`, and the final fold and the query round forward their oracles. Only the query
round runs a query program, and it is the last stage.

## Main definitions

* `Fri.Choreo.foldDraw`, `Fri.Choreo.finalDraw`, `Fri.Choreo.queryDraw`: the uniform challenge
  samplers of the three round protocols.
* `Fri.Choreo.foldSegment`: fold round `i` in front of a chain from boundary `i + 1`.
* `Fri.Choreo.tail`: the final fold, then the query round.
* `Fri.Choreo.chain`: the whole protocol.
-/

@[expose] public section

namespace Fri.Choreo

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp

variable {F : Type} [Field F] [DecidableEq F] [SampleableType F]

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

variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+) (d : ℕ+) (l : ℕ)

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

/-- **The end of FRI**: the final fold `finalFold s d`, then the query round `queryRound ω s l`,
with challenges drawn by `finalDraw` and `queryDraw`. -/
def tail :
    StageChain.Composed (Fin k → F) (historySlot F k).bundle (FinalStatement F k)
      (historySlot F k).bundle :=
  .cons (finalProtocol F) (Choreo.oracleVerifier (finalFold s d)) (finalDraw F)
    (Choreo.oracleAccepts (finalFold s d)) fun _ =>
  .cons (queryProtocol n l) (Choreo.oracleVerifier (queryRound ω s l)) (queryDraw n l)
    (Choreo.oracleAccepts (queryRound ω s l)) fun _ =>
  .nil _

/-- **The FRI protocol**: the fold rounds `foldRound s 0, …, foldRound s (k - 1)`, then the final
fold and the query round (`tail`). It starts from the empty list of challenges and the history
of the input word, and ends with all `k + 1` challenges, the final polynomial and the history of
`k + 1` words. -/
def chain :
    StageChain.Composed (Fin 0 → F) (historySlot F 0).bundle (FinalStatement F k)
      (historySlot F k).bundle :=
  StageChain.Composed.iterate k (StmtIn := fun i => Fin i → F)
    (B := fun i => (historySlot F i).bundle) (foldSegment s) (tail ω s d l)

end Fri.Choreo
