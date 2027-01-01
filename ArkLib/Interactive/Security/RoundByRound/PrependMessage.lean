/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.RoundByRound.Insert

/-!
# Round-by-round soundness after a prepended prover message

The protocol `ProtocolSpec.message X fun _ => p` sends one prover message of type `X` and then
runs `p`. The rest of the protocol does not depend on the value of the message. If the accepting
condition ignores that message, round-by-round soundness of `p` transfers to the longer protocol.
Each challenge node keeps the error of the node of `p` below the message. The state function is
the language before the message and the state function of `p` after it.

A path of the longer protocol meets the challenges of its path through `p`, so the
state-restoration error `Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c`
does not grow.

A challenge node of the longer protocol is determined by the prepended message and its node of
`p`. The first message therefore separates the challenge keys of a state-restoration game: a
different message gives a different key at the same node of `p`.

Inserting messages before every challenge (`ArkLib.Interactive.Security.RoundByRound.Insert`)
does not cover this case, because the prepended message comes before the first move of `p` and
not before its first challenge.

## Main definitions

* `ChallengeNode.dropMessage`, `ChallengeNode.firstMessage`: the node of `p` and the prepended
  message of a challenge node of the longer protocol.
* `ChallengeNode.dropSender` and `StateFunction.prependMove`: transport challenge nodes and the
  state function for a fixed continuation under any role assignment.

## Main statements

* `rbrSoundness_prependSender`: the generic lift across an ignored sender move.
* `rbrSoundness_prependMessage`: round-by-round soundness of `p` gives round-by-round soundness of
  the longer protocol with the errors `fun c => ε c.dropMessage`.
* `srError_dropMessage_le`: the state-restoration error of these errors is at most that of `ε`.
* `ChallengeNode.ext_firstMessage_dropMessage`: a challenge node is determined by its prepended
  message and its node of `p`. `ChallengeNode.child` is the inverse of
  `(ChallengeNode.firstMessage, ChallengeNode.dropMessage)`.
* `ChallengeNode.child_mem_challengeNodesOn`: every challenge node on `path.2` embeds into a
  challenge node on `path`.

Parts of this file were produced with Codex (OpenAI) and Gemini (Google).
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

universe u

section Sender

variable {P : PFunctor.{u, 0}} {roles : PFunctor.Lens P rolePoly0}
  {a₀ : P.A} {protocol : FreeM P Unit}

variable {StmtIn : Type} {language : Set StmtIn}
  {accepts : StmtIn → Generic.Transcript roles protocol → Prop}

/-- Remove a sender node whose branches all continue with the same protocol. -/
def ChallengeNode.dropSender (c : ChallengeNode roles (FreeM.liftBind a₀ fun _ => protocol))
    (hs : owner roles a₀ = .sender) : ChallengeNode roles protocol :=
  match c with
  | ⟨.inl _, h⟩ => nomatch hs.symm.trans h
  | ⟨.inr ⟨_, n⟩, h⟩ => ⟨n, h⟩

/-- The state function after a move ignored by the accepting condition.
At the root it tests membership in the language. Below the root it uses `F` on the suffix. -/
def StateFunction.prependMove (a₀ : P.A)
    (F : StateFunction roles protocol StmtIn language accepts) :
    StateFunction roles (FreeM.liftBind a₀ fun _ => protocol) StmtIn language
      (fun stmt tr => accepts stmt tr.2) where
  toFun {_} pathPrefix history stmt := match pathPrefix, history with
    | .root _, _ => stmt ∈ language
    | .down _ tail, history => F.toFun tail history.2 stmt
  emptyTranscript _ h := h
  proverMove pathPrefix history stmt hs hn x := by
    cases pathPrefix with
    | root => exact fun h => hn (F.emptyTranscript stmt h)
    | down b tail => exact F.proverMove tail history.2 stmt hs hn x
  fullTranscript pathPrefix history stmt hn := by
    cases pathPrefix with
    | down b tail =>
      obtain ⟨⟨_, rfl⟩, rest⟩ := history
      exact F.fullTranscript tail rest stmt hn

/-- **Round-by-round soundness survives a prepended prover message.** If the accepting condition
ignores the message, each challenge node keeps the error of its node of `protocol`. The samplers
of both protocols may be any instances. -/
theorem rbrSoundness_prependSender (hs : owner roles a₀ = .sender)
    [∀ c, SampleableType (challengeSpec roles protocol c)]
    [∀ c, SampleableType (challengeSpec roles (FreeM.liftBind a₀ fun _ => protocol) c)]
    {ε : ChallengeNode roles protocol → ℝ≥0∞}
    (h : rbrSoundness roles protocol language accepts ε) :
    rbrSoundness roles (FreeM.liftBind a₀ fun _ => protocol) language
      (fun stmt tr => accepts stmt tr.2) fun c => ε (c.dropSender hs) := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F.prependMove a₀, fun stmt hstmt a next pathPrefix hr history => ?_⟩
  cases pathPrefix with
  | root => exact nomatch hs.symm.trans hr
  | down b tail =>
    let E : Move roles a → Prop := fun x => ¬ F.toFun tail history.2 stmt ∧
      F.toFun (tail.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles tail history.2 x) stmt
    refine le_of_eq_of_le ?_ (hF stmt hstmt a next tail hr history.2)
    let i₁ : SampleableType (challengeSpec roles (FreeM.liftBind a₀ fun _ => protocol)
      (spineChallenge roles (.down b tail) hr)) := inferInstance
    let i₂ : SampleableType (challengeSpec roles protocol (spineChallenge roles tail hr)) :=
      inferInstance
    exact (prEvent_map _ _ E).trans ((@prEvent_uniformSample_cast _ _ i₁ i₂ rfl fun x =>
      E (Eq.mp (congrArg (Move roles) (spineNode_position tail)) x)).trans
        (prEvent_map _ _ E).symm)

end Sender

variable {X : Type} {p : ProtocolSpec}

/-- The challenge node of `p` below the prepended message. -/
def ChallengeNode.dropMessage
    (c : ChallengeNode plainRoles (ProtocolSpec.message X fun _ => p)) :
    ChallengeNode plainRoles p :=
  ChallengeNode.dropSender (a₀ := PlainPos.message X) c rfl

/-- The prepended message on the way to a challenge node. -/
def ChallengeNode.firstMessage :
    ChallengeNode plainRoles (ProtocolSpec.message X fun _ => p) → X
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨x, _⟩, _⟩ => x

/-- A challenge node below the prepended message is determined by that message and its node
of `p`. -/
theorem ChallengeNode.ext_firstMessage_dropMessage
    {c₁ c₂ : ChallengeNode plainRoles (ProtocolSpec.message X fun _ => p)}
    (hx : c₁.firstMessage = c₂.firstMessage) (hn : c₁.dropMessage = c₂.dropMessage) :
    c₁ = c₂ := by
  rcases c₁ with ⟨_ | ⟨x₁, n₁⟩, h₁⟩
  · exact nomatch h₁
  rcases c₂ with ⟨_ | ⟨x₂, n₂⟩, h₂⟩
  · exact nomatch h₂
  cases hx
  simp only [ChallengeNode.dropMessage, ChallengeNode.dropSender] at hn
  cases hn
  rfl

/-- Dropping the message from the embedding `ChallengeNode.child x c` gives `c` back. -/
@[simp]
theorem ChallengeNode.dropMessage_child (x : X) (c : ChallengeNode plainRoles p) :
    (ChallengeNode.child (roles := plainRoles) (a := .message X) (next := fun _ => p) x
      c).dropMessage = c :=
  rfl

/-- The embedding `ChallengeNode.child x c` records the message `x`. -/
@[simp]
theorem ChallengeNode.firstMessage_child (x : X) (c : ChallengeNode plainRoles p) :
    (ChallengeNode.child (roles := plainRoles) (a := .message X) (next := fun _ => p) x
      c).firstMessage = x :=
  rfl

/-- A challenge node below the prepended message is the embedding of its node of `p`. -/
theorem ChallengeNode.child_firstMessage_dropMessage
    (c : ChallengeNode plainRoles (ProtocolSpec.message X fun _ => p)) :
    ChallengeNode.child (roles := plainRoles) (a := .message X) (next := fun _ => p)
      c.firstMessage c.dropMessage = c :=
  ChallengeNode.ext_firstMessage_dropMessage rfl rfl

/-- The challenge type at a node below the prepended message is the one at its node of `p`. -/
theorem challengeSpec_dropMessage
    (c : ChallengeNode plainRoles (ProtocolSpec.message X fun _ => p)) :
    challengeSpec plainRoles (ProtocolSpec.message X fun _ => p) c =
      challengeSpec plainRoles p c.dropMessage :=
  match c with
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, _⟩, _⟩ => rfl

/-- Samplers for the challenges below the prepended message, read off those of `p`. -/
@[instance_reducible]
def sampleablePrependMessage [inst : ∀ c, SampleableType (challengeSpec plainRoles p c)]
    (c : ChallengeNode plainRoles (ProtocolSpec.message X fun _ => p)) :
    SampleableType (challengeSpec plainRoles (ProtocolSpec.message X fun _ => p) c) :=
  (challengeSpec_dropMessage c) ▸ inst c.dropMessage

section RoundByRound

variable {StmtIn : Type} {language : Set StmtIn} {accepts : StmtIn → Transcript p → Prop}

/-- **Round-by-round soundness survives a prepended prover message.** If the accepting condition
ignores the message, each challenge node keeps the error of its node of `p`. The samplers of
both protocols may be any instances. -/
theorem rbrSoundness_prependMessage
    [∀ c, SampleableType (challengeSpec plainRoles p c)]
    [i : ∀ c, SampleableType (challengeSpec plainRoles (ProtocolSpec.message X fun _ => p) c)]
    {ε : ChallengeNode plainRoles p → ℝ≥0∞}
    (h : rbrSoundness plainRoles p language accepts ε) :
    rbrSoundness plainRoles (ProtocolSpec.message X fun _ => p) language
      (fun stmt tr => accepts stmt tr.2) fun c => ε c.dropMessage := by
  let : ∀ c, SampleableType
      (challengeSpec plainRoles (FreeM.liftBind (PlainPos.message X) fun _ => p) c) := i
  exact rbrSoundness_prependSender (a₀ := PlainPos.message X) rfl h

end RoundByRound

/-! ### Error bounds -/

/-- The errors along a path below the prepended message are those along its path through `p`. -/
theorem sum_challengeNodesOn_dropMessage (ε : ChallengeNode plainRoles p → ℝ≥0∞)
    (path : Path (ProtocolSpec.message X fun _ => p)) :
    ∑ c ∈ challengeNodesOn plainRoles (ProtocolSpec.message X fun _ => p) path, ε c.dropMessage =
      ∑ c ∈ challengeNodesOn plainRoles p path.2, ε c :=
  sum_challengeNodesOn_sender (roles := plainRoles) (a := PlainPos.message X)
    (next := fun _ => p) rfl (fun c => ε c.dropMessage) path.1 path.2

/-- Every challenge node of `p` on `path.2` embeds into a challenge node of
`ProtocolSpec.message X fun _ => p` on `path`. -/
theorem ChallengeNode.child_mem_challengeNodesOn {path : Path (ProtocolSpec.message X fun _ => p)}
    {c : ChallengeNode plainRoles p} (hc : c ∈ challengeNodesOn plainRoles p path.2) :
    ChallengeNode.child (roles := plainRoles) (a := .message X) (next := fun _ => p) path.1 c ∈
      challengeNodesOn plainRoles (ProtocolSpec.message X fun _ => p) path := by
  classical
  let target := ChallengeNode.child (roles := plainRoles) (a := .message X) (next := fun _ => p)
    path.1 c
  have hsum := sum_challengeNodesOn_sender (roles := plainRoles) (a := PlainPos.message X)
    (next := fun _ => p) rfl (fun y => if y = target then (1 : ℝ≥0∞) else 0) path.1 path.2
  have hcongr : ∀ c',
      (ChallengeNode.child (roles := plainRoles) (a := .message X) (next := fun _ => p)
        path.1 c' = target) ↔ c' = c := fun c' =>
    ⟨congrArg ChallengeNode.dropMessage, fun h => h ▸ rfl⟩
  have hrhs : ∑ c' ∈ challengeNodesOn plainRoles p path.2,
      (if ChallengeNode.child (roles := plainRoles) (a := .message X) (next := fun _ => p)
          path.1 c' = target
      then (1 : ℝ≥0∞) else 0) = 1 := by
    simp only [hcongr, Finset.sum_ite_eq', hc, ↓reduceIte]
  have hlhs := Finset.sum_ite_eq'
    (challengeNodesOn plainRoles (ProtocolSpec.message X fun _ => p) path) target
    (fun _ => (1 : ℝ≥0∞))
  have heq : (if target ∈ challengeNodesOn plainRoles (ProtocolSpec.message X fun _ => p) path
      then (1 : ℝ≥0∞) else 0) = 1 :=
    hlhs.symm.trans (hsum.trans hrhs)
  by_contra hnot
  have hnot' : target ∉ challengeNodesOn plainRoles (ProtocolSpec.message X fun _ => p) path :=
    hnot
  rw [ite_eq_right hnot'] at heq
  exact zero_ne_one heq

/-- The state-restoration error of the errors `fun c => ε c.dropMessage` is at most that of `ε`
on `p`. -/
theorem srError_dropMessage_le (Q : ℕ) (ε : ChallengeNode plainRoles p → ℝ≥0∞) :
    Q * (⨆ c : ChallengeNode plainRoles (ProtocolSpec.message X fun _ => p), ε c.dropMessage) +
        ⨆ path, ∑ c ∈ challengeNodesOn plainRoles (ProtocolSpec.message X fun _ => p) path,
          ε c.dropMessage ≤
      Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles p path, ε c :=
  srError_comap_le Q ε _ (fun path => path.2) fun path =>
    (sum_challengeNodesOn_dropMessage ε path).le

end Interactive
