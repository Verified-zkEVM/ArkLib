/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Alexander Hicks
-/
module

public import ArkLib.Interactive.FiatShamir.Soundness
public import ArkLib.Interactive.Security.RoundByRound.PrependMessage

/-!
# Public salt in the canonical Fiat–Shamir target

The initial prover message places the salt in every subsequent challenge key. The source
verifier decides using the remaining protocol transcript.

Round-by-round soundness of the source verifier `V` gives state-restoration soundness of
`prependSaltVerifier V δ` with the errors and paths of `V`:

`Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c`,

and `(Q + k) * e` when every node error is at most `e` and every path has at most `k`
challenges. The bound assumes that every keyed prover query counts toward the budget `Q`,
including a query whose key is already in the cache. The premise is round-by-round soundness of
`V`. State-restoration soundness of `V` alone is a weaker premise here: the prover can choose a
new salt at any query. Distinct salts select disjoint sets of challenge keys. The game keeps
the same world, cache and query budget across salts.

## Main statements

* `rbrSoundness_prependSaltVerifier`: round-by-round soundness of `V` gives round-by-round
  soundness of `prependSaltVerifier V δ`, with the error of each node below the salt.
* `srSoundness_prependSaltVerifier`, `srSoundness_prependSaltVerifier_uniform`:
  state-restoration soundness of `prependSaltVerifier V δ` from round-by-round soundness of `V`.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp
open scoped ENNReal

/-- Add a public salt as the first prover message. -/
def saltedProtocol (U : Type) (δ : Nat) (protocol : ProtocolSpec) : ProtocolSpec :=
  ProtocolSpec.message (Vector U δ) fun _ => protocol

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
  {StmtOut : Type}

/-- The challenge node of the salted protocol that follows the salt `salt`. -/
def saltedNode {δ : Nat} {protocol : ProtocolSpec} (salt : Vector U δ)
    (node : ChallengeNode plainRoles protocol) :
    ChallengeNode plainRoles (saltedProtocol U δ protocol) :=
  ChallengeNode.child (roles := plainRoles) (a := .message (Vector U δ))
    (next := fun _ => protocol)
    salt node

@[simp]
theorem firstMessage_saltedNode {δ : Nat} (salt : Vector U δ)
    (node : ChallengeNode plainRoles protocol) : (saltedNode salt node).firstMessage = salt :=
  rfl

@[simp]
theorem dropMessage_saltedNode {δ : Nat} (salt : Vector U δ)
    (node : ChallengeNode plainRoles protocol) : (saltedNode salt node).dropMessage = node :=
  rfl

/-- Equal salted nodes have the same salt and the same source node. -/
theorem saltedNode_inj {δ : Nat} {protocol : ProtocolSpec} {salt salt' : Vector U δ}
    {node node' : ChallengeNode plainRoles protocol} :
    saltedNode salt node = saltedNode salt' node' ↔ salt = salt' ∧ node = node' := by
  constructor
  · exact fun h => ⟨congrArg ChallengeNode.firstMessage h, congrArg ChallengeNode.dropMessage h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Run the source verifier on the suffix following the public salt. -/
def prependSaltVerifier (V : Interactive.Verifier ambient protocol StmtIn StmtOut) (δ : Nat) :
    Interactive.Verifier ambient (saltedProtocol U δ protocol) StmtIn StmtOut where
  verify stmt tr := V.verify stmt tr.2

/-- Samplers for the challenges of the salted protocol, read off those of the protocol. -/
@[instance_reducible]
def sampleableSaltedProtocol [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {δ : Nat} (c : ChallengeNode plainRoles (saltedProtocol U δ protocol)) :
    SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) c) :=
  sampleablePrependMessage (X := Vector U δ) c

section Soundness

variable {V : Interactive.Verifier ambient protocol StmtIn StmtOut} {δ : Nat}
  {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
  {ε : ChallengeNode plainRoles protocol → ℝ≥0∞}
  [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
  [∀ c, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) c)]

/-- **Round-by-round soundness of the salted verifier.** Each challenge node keeps the error of
its node below the salt. The samplers of the salted protocol may be any instances. -/
theorem rbrSoundness_prependSaltVerifier {σ : Type} [Nonempty σ]
    {impl : QueryImpl ambient (StateT σ ProbComp)}
    (h : V.rbrSoundness impl inputLanguage outputLanguage ε) :
    (prependSaltVerifier (U := U) V δ).rbrSoundness impl inputLanguage outputLanguage
      fun c => ε c.dropMessage := by
  have hv : (fun stmt tr => (prependSaltVerifier (U := U) V δ).validAcceptance impl stmt tr
      outputLanguage) = fun stmt (tr : Transcript (saltedProtocol U δ protocol)) =>
        V.validAcceptance impl stmt tr.2 outputLanguage := rfl
  unfold Verifier.rbrSoundness Verifier.rbrSoundnessUsing
  rw [hv]
  exact @rbrSoundness_prependMessage (Vector U δ) protocol StmtIn inputLanguage _ _
    ‹∀ c, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) c)› ε h

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  {world : StatefulOracle unifSpec ambient}
  {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles (saltedProtocol U δ protocol))) → Prop}
  [DecidablePred counts] {Q : ℕ}

/-- **State-restoration soundness of the salted verifier from round-by-round soundness.** The
error is that of `V` on the protocol without the salt. Every keyed prover query counts toward the
budget `Q` (`hcounts`). -/
theorem srSoundness_prependSaltVerifier [Nonempty world.State]
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) :
    (prependSaltVerifier (U := U) V δ).srSoundness world counts inputLanguage outputLanguage Q
      (Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) :=
  (prependSaltVerifier (U := U) V δ).srSoundness_mono world counts
    (Verifier.srSoundness_of_rbrSoundness (rbrSoundness_prependSaltVerifier h) hcounts) le_rfl
    (srError_dropMessage_le Q ε)

/-- `srSoundness_prependSaltVerifier` with node errors at most `e` and at most `k` challenges on
each path: the error is `(Q + k) * e`. -/
theorem srSoundness_prependSaltVerifier_uniform [Nonempty world.State] {k : ℕ} {e : ℝ≥0∞}
    (h : V.rbrSoundness world.impl inputLanguage outputLanguage ε)
    (hcounts : ∀ key, counts (.inr (.inr key))) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles protocol path).card ≤ k) :
    (prependSaltVerifier (U := U) V δ).srSoundness world counts inputLanguage outputLanguage Q
      ((Q + k : ℕ) * e) :=
  (prependSaltVerifier (U := U) V δ).srSoundness_mono world counts
    (srSoundness_prependSaltVerifier h hcounts) le_rfl (srError_le_uniform hε hcount)

end Soundness

end Interactive.DuplexSponge
