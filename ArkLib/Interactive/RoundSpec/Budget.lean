/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.RoundSpec
public import ArkLib.Interactive.Security.Implications.RoundByRound

/-!
# Challenge nodes and per-round errors for plain round specifications

Every shape path through a round specification meets one challenge node per round. State
restoration charges each adversarial query at most the largest round error and charges completion
the sum of the round errors. `Interactive.StateRestoration.Round` is the oracle-game analogue,
where each prover message has a query interface.
-/

@[expose] public section

namespace Interactive.RoundSpec

open Interaction PFunctor FreeM OracleSpec
open scoped ENNReal

variable {n : ℕ}

/-- The round of a challenge node, counted from zero. -/
def nodeRound : {n : ℕ} → (rounds : RoundSpec n) →
    ChallengeNode plainSig rounds.protocol → Fin n
  | 0, _, ⟨node, _⟩ => node.elim
  | _ + 1, _, ⟨.inl _, h⟩ => nomatch h
  | _ + 1, _, ⟨.inr ⟨_, .inl _⟩, _⟩ => 0
  | _ + 1, rounds, ⟨.inr ⟨_, .inr ⟨_, node⟩⟩, h⟩ =>
    (rounds.tail.nodeRound ⟨node, h⟩).succ

/-- The response type at a challenge node is the challenge type of its round. -/
theorem challengeSpec_eq : {n : ℕ} → (rounds : RoundSpec n) →
    (c : ChallengeNode plainSig rounds.protocol) →
    challengeSpec plainSig rounds.protocol c = rounds.Challenge (rounds.nodeRound c)
  | 0, _, ⟨node, _⟩ => node.elim
  | _ + 1, _, ⟨.inl _, h⟩ => nomatch h
  | _ + 1, _, ⟨.inr ⟨_, .inl _⟩, _⟩ => rfl
  | _ + 1, rounds, ⟨.inr ⟨_, .inr ⟨_, node⟩⟩, h⟩ =>
    rounds.tail.challengeSpec_eq ⟨node, h⟩

/-- Each challenge node uses the sampler of its round's challenge type. -/
instance sampleableChallenge (rounds : RoundSpec n)
    [sample : ∀ i, SampleableType (rounds.Challenge i)]
    (c : ChallengeNode plainSig rounds.protocol) :
    SampleableType (challengeSpec plainSig rounds.protocol c) :=
  rounds.challengeSpec_eq c ▸ sample (rounds.nodeRound c)

/-- Local errors indexed by round, in protocol order. -/
abbrev RoundErrors (_rounds : RoundSpec n) := Fin n → ℝ≥0∞

/-- The error of a challenge node is the error of its round. -/
def roundEps (rounds : RoundSpec n) (errors : rounds.RoundErrors) :
    ChallengeNode plainSig rounds.protocol → ℝ≥0∞ :=
  errors ∘ rounds.nodeRound

/-- The error of a challenge node is at most the largest round error. -/
theorem roundEps_le_max (rounds : RoundSpec n) (errors : rounds.RoundErrors)
    (c : ChallengeNode plainSig rounds.protocol) :
    rounds.roundEps errors c ≤ ⨆ i, errors i :=
  le_iSup errors (rounds.nodeRound c)

/-- A state-restoration key is charged the error of its node's round. -/
def keyError {S : Type} (rounds : RoundSpec n) (errors : rounds.RoundErrors)
    (key : S × ChallengeNode plainSig rounds.protocol) : ℝ≥0∞ :=
  rounds.roundEps errors key.2

/-- Every state-restoration key costs at most the largest round error. -/
theorem keyError_le_max {S : Type} (rounds : RoundSpec n) (errors : rounds.RoundErrors)
    (key : S × ChallengeNode plainSig rounds.protocol) :
    rounds.keyError errors key ≤ ⨆ i, errors i :=
  rounds.roundEps_le_max errors key.2

/-- The sum of the node errors on a shape path is the sum of the round errors. -/
theorem sum_challengeNodesOn (rounds : RoundSpec n) (errors : rounds.RoundErrors)
    (path : Path rounds.protocol) :
    ∑ c ∈ challengeNodesOn plainSig rounds.protocol path, rounds.roundEps errors c =
      ∑ i, errors i := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact Finset.sum_empty
  | succ n ih =>
    rcases path with ⟨m, ⟨⟨⟩, path⟩⟩
    let first := Protocol.challenge (rounds.Challenge 0) rounds.tail.protocol
    calc
      _ = ∑ c ∈ challengeNodesOn plainSig first ⟨(), path⟩,
          rounds.roundEps errors ⟨.inr ⟨m, c.val⟩, c.property⟩ :=
        sum_challengeNodesOn_sender (l := plainSig) (a := .message (rounds.Message 0))
          (next := fun _ => first) rfl _ m ⟨(), path⟩
      _ = errors 0 + ∑ c ∈ challengeNodesOn plainSig rounds.tail.protocol path,
          rounds.tail.roundEps (fun i => errors i.succ) c :=
        sum_challengeNodesOn_receiver (l := plainSig) (a := .challenge (rounds.Challenge 0))
          (next := fun _ => rounds.tail.protocol) rfl _ () path
      _ = _ := by rw [ih, Fin.sum_univ_succ]

/-- Every shape path meets exactly as many challenge nodes as there are rounds. -/
theorem card_challengeNodesOn (rounds : RoundSpec n) (path : Path rounds.protocol) :
    (challengeNodesOn plainSig rounds.protocol path).card = n := by
  have h := rounds.sum_challengeNodesOn (fun _ => 1) path
  simp only [roundEps, Function.comp_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_fin] at h
  exact_mod_cast h

/-- With at most `Q` adversarial queries, the state-restoration error is at most `Q` times the
largest round error plus the sum of the round errors. -/
theorem srError_le_rounds (rounds : RoundSpec n) (errors : rounds.RoundErrors) (Q : ℕ) :
    Q * (⨆ c, rounds.roundEps errors c) +
        (⨆ path, ∑ c ∈ challengeNodesOn plainSig rounds.protocol path, rounds.roundEps errors c) ≤
      Q * (⨆ i, errors i) + ∑ i, errors i :=
  add_le_add (mul_le_mul_right (iSup_le (rounds.roundEps_le_max errors)) _)
    (iSup_le fun path => (rounds.sum_challengeNodesOn errors path).le)

end Interactive.RoundSpec
