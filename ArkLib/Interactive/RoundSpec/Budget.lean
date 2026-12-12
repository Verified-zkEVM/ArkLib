/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.RoundSpec
public import ArkLib.Interactive.Security.Implications.RoundByRound

/-!
# Challenge nodes and per-round errors for plain round specifications

Every path of the protocol spec through a round specification meets one challenge node per round. In
the state-restoration error bound, each adversarial query contributes at most the supremum of the
round errors, and completion contributes their sum. In the oracle analogue,
`Interactive.StateRestoration.Round` specifies a query interface for each prover message and a
sampler for each challenge.
-/

@[expose] public section

namespace Interactive.RoundSpec

open Interaction PFunctor FreeM OracleSpec
open scoped ENNReal

variable {n : ℕ}

/-- A protocol endpoint has no challenge node. -/
theorem noChallengeAtEndpoint (last : Option Type)
    (c : ChallengeNode plainRoles (endpointProtocolSpec last)) : False := by
  cases last with
  | none => exact c.val.elim
  | some X =>
    rcases c with ⟨(_ | ⟨_, node⟩), h⟩
    · exact nomatch h
    · exact node.elim

/-- A challenge node in a nonempty round specification is equivalent to the first prover
message paired with either `Unit` for the first challenge or a challenge node in the tail. -/
def challengeNodeStep (rounds : RoundSpec (n + 1)) :
    ChallengeNode plainRoles rounds.protocolSpec ≃
      rounds.Message 0 × (Unit ⊕ ChallengeNode plainRoles rounds.tail.protocolSpec) where
  toFun
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨m, .inl _⟩, _⟩ => (m, .inl ())
    | ⟨.inr ⟨m, .inr ⟨_, node⟩⟩, h⟩ => (m, .inr ⟨node, h⟩)
  invFun
    | ⟨m, .inl _⟩ => ⟨.inr ⟨m, .inl ⟨⟩⟩, rfl⟩
    | ⟨m, .inr ⟨node, h⟩⟩ => ⟨.inr ⟨m, .inr ⟨(), node⟩⟩, h⟩
  left_inv := by
    rintro ⟨(_ | ⟨m, _ | ⟨_, node⟩⟩), h⟩
    · exact nomatch h
    · rfl
    · rfl
  right_inv := by rintro ⟨_, (_ | _)⟩ <;> rfl

/-- Challenge-node equality compares the prover messages through the node and its round index.
The final prover message comes after every challenge node. -/
instance decidableEq_challengeNode : {n : ℕ} → (rounds : RoundSpec n) →
    [∀ i, DecidableEq (rounds.Message i)] →
    DecidableEq (ChallengeNode plainRoles rounds.protocolSpec)
  | 0, rounds, _ => fun c => (noChallengeAtEndpoint rounds.finalMessage c).elim
  | _ + 1, rounds, eq =>
    letI : DecidableEq (rounds.Message 0) := eq 0
    letI : DecidableEq (ChallengeNode plainRoles rounds.tail.protocolSpec) :=
      @decidableEq_challengeNode _ rounds.tail (fun i => eq i.succ)
    (challengeNodeStep rounds).injective.decidableEq

/-- The round of a challenge node, counted from zero. -/
def nodeRound : {n : ℕ} → (rounds : RoundSpec n) →
    ChallengeNode plainRoles rounds.protocolSpec → Fin n
  | 0, rounds, c => (noChallengeAtEndpoint rounds.finalMessage c).elim
  | _ + 1, _, ⟨.inl _, h⟩ => nomatch h
  | _ + 1, _, ⟨.inr ⟨_, .inl _⟩, _⟩ => 0
  | _ + 1, rounds, ⟨.inr ⟨_, .inr ⟨_, node⟩⟩, h⟩ =>
    (rounds.tail.nodeRound ⟨node, h⟩).succ

/-- The response type at a challenge node is the challenge type of its round. -/
theorem challengeSpec_eq : {n : ℕ} → (rounds : RoundSpec n) →
    (c : ChallengeNode plainRoles rounds.protocolSpec) →
    challengeSpec plainRoles rounds.protocolSpec c = rounds.Challenge (rounds.nodeRound c)
  | 0, rounds, c => (noChallengeAtEndpoint rounds.finalMessage c).elim
  | _ + 1, _, ⟨.inl _, h⟩ => nomatch h
  | _ + 1, _, ⟨.inr ⟨_, .inl _⟩, _⟩ => rfl
  | _ + 1, rounds, ⟨.inr ⟨_, .inr ⟨_, node⟩⟩, h⟩ =>
    rounds.tail.challengeSpec_eq ⟨node, h⟩

/-- Each challenge node uses the sampler of its round's challenge type. -/
instance sampleableChallenge (rounds : RoundSpec n)
    [sample : ∀ i, SampleableType (rounds.Challenge i)]
    (c : ChallengeNode plainRoles rounds.protocolSpec) :
    SampleableType (challengeSpec plainRoles rounds.protocolSpec c) :=
  rounds.challengeSpec_eq c ▸ sample (rounds.nodeRound c)

/-- One nonnegative extended real error bound for each round, in protocol order. -/
abbrev RoundErrors (_rounds : RoundSpec n) := Fin n → ℝ≥0∞

/-- The error of a challenge node is the error of its round. -/
def roundEps (rounds : RoundSpec n) (errors : rounds.RoundErrors) :
    ChallengeNode plainRoles rounds.protocolSpec → ℝ≥0∞ :=
  errors ∘ rounds.nodeRound

/-- The error of each challenge node is at most the supremum of the round errors. -/
theorem roundEps_le_max (rounds : RoundSpec n) (errors : rounds.RoundErrors)
    (c : ChallengeNode plainRoles rounds.protocolSpec) :
    rounds.roundEps errors c ≤ ⨆ i, errors i :=
  le_iSup errors (rounds.nodeRound c)

/-- The error assigned to a state-restoration key depends only on the round of its challenge
node. -/
def keyError {StmtIn : Type} (rounds : RoundSpec n) (errors : rounds.RoundErrors)
    (key : StmtIn × ChallengeNode plainRoles rounds.protocolSpec) : ℝ≥0∞ :=
  rounds.roundEps errors key.2

/-- The error assigned to each state-restoration key is at most the supremum of the round
errors. -/
theorem keyError_le_max {StmtIn : Type} (rounds : RoundSpec n) (errors : rounds.RoundErrors)
    (key : StmtIn × ChallengeNode plainRoles rounds.protocolSpec) :
    rounds.keyError errors key ≤ ⨆ i, errors i :=
  rounds.roundEps_le_max errors key.2

/-- The sum of the node errors on a path of the protocol spec is the sum of the round errors. -/
theorem sum_challengeNodesOn (rounds : RoundSpec n) (errors : rounds.RoundErrors)
    (path : Path rounds.protocolSpec) :
    ∑ c ∈ challengeNodesOn plainRoles rounds.protocolSpec path, rounds.roundEps errors c =
      ∑ i, errors i := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    exact Finset.sum_eq_zero fun c _ => (noChallengeAtEndpoint rounds.finalMessage c).elim
  | succ n ih =>
    rcases path with ⟨m, ⟨⟨⟩, path⟩⟩
    let first := ProtocolSpec.challenge (rounds.Challenge 0) rounds.tail.protocolSpec
    calc
      _ = ∑ c ∈ challengeNodesOn plainRoles first ⟨(), path⟩,
          rounds.roundEps errors ⟨.inr ⟨m, c.val⟩, c.property⟩ :=
        sum_challengeNodesOn_sender (roles := plainRoles) (a := .message (rounds.Message 0))
          (next := fun _ => first) rfl _ m ⟨(), path⟩
      _ = errors 0 + ∑ c ∈ challengeNodesOn plainRoles rounds.tail.protocolSpec path,
          rounds.tail.roundEps (fun i => errors i.succ) c :=
        sum_challengeNodesOn_receiver (roles := plainRoles) (a := .challenge (rounds.Challenge 0))
          (next := fun _ => rounds.tail.protocolSpec) rfl _ () path
      _ = _ := by rw [ih, Fin.sum_univ_succ]

/-- Every path of the protocol spec meets exactly as many challenge nodes as there are rounds. -/
theorem card_challengeNodesOn (rounds : RoundSpec n) (path : Path rounds.protocolSpec) :
    (challengeNodesOn plainRoles rounds.protocolSpec path).card = n := by
  have h := rounds.sum_challengeNodesOn (fun _ => 1) path
  simp only [roundEps, Function.comp_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_fin] at h
  exact_mod_cast h

/-- The bound for `Q` adversarial queries plus completion is at most `Q` times the supremum
of the round errors plus their sum. The query term uses the supremum over challenge nodes, and
the completion term uses the supremum of the node-error sums over paths of the protocol spec. -/
theorem srError_le_rounds (rounds : RoundSpec n) (errors : rounds.RoundErrors) (Q : ℕ) :
    Q * (⨆ c, rounds.roundEps errors c) +
        (⨆ path, ∑ c ∈ challengeNodesOn plainRoles rounds.protocolSpec path,
          rounds.roundEps errors c) ≤
      Q * (⨆ i, errors i) + ∑ i, errors i :=
  add_le_add (mul_le_mul_right (iSup_le (rounds.roundEps_le_max errors)) _)
    (iSup_le fun path => (rounds.sum_challengeNodesOn errors path).le)

end Interactive.RoundSpec
