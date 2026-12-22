/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LockstepInjectivity
public import ArkLib.Interactive.FiatShamir.DuplexSponge.StaticCodec

/-!
# Parsing honest squeeze inputs

Re-exports `HonestOps`, `HonestChain`, and `LockstepInjectivity`, which prove tree-general
honest-parse stability (`honestSqueezeInput_append`) and injectivity
(`Codec.honestSqueezeInput_injective`) under `Codec.ChallengesAligned`.

The temporary `StaticCodec` forwarding lemmas below keep Phase 3 modules building until they are
migrated off `StaticProtocol` / `StaticCodec`.
-/

@[expose] public section

namespace Interactive.DuplexSponge.StaticCodec

open Interaction.TwoParty.Lens

variable {StmtIn U : Type}

/-- The operations that `spongeToChallenge` performs before a challenge node (static shim). -/
def opsToChallenge : (schedule : StaticProtocol) → StaticCodec U schedule →
    ChallengeNode plainRoles schedule.toProtocol → List (SpongeOp U)
  | .done, .done, node => node.val.elim
  | .message _ _, .message _ _ _ _ _ _, ⟨.inl (), h⟩ => nomatch h
  | .message _ tail, .message _ encode _ _ _ next, ⟨.inr ⟨move, node⟩, h⟩ =>
      (encode move).toList.map .write ++ opsToChallenge tail next ⟨node, h⟩
  | .challenge _ _, .challenge _ _ _ _, ⟨.inl (), _⟩ => []
  | .challenge _ tail, .challenge size _ _ next, ⟨.inr ⟨⟨⟩, node⟩, h⟩ =>
      List.replicate size .read ++ opsToChallenge tail next ⟨node, h⟩

/-- The operations of an honest evaluation up to the call named by a squeeze key (static shim). -/
def opsToKey {δ : Nat} (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (key : SqueezeKey StmtIn U δ schedule.toProtocol) : List (SpongeOp U) :=
  key.salt.toList.map .write ++ opsToChallenge schedule sc key.node ++
    List.replicate key.block .permute

/-- Static alignment predicate forwarding to `Codec.AlignedFrom`. -/
def AlignedFrom : {schedule : StaticProtocol} → Bool → StaticCodec U schedule → Prop
  | _, _, .done => True
  | _, fresh, .message size _ _ _ _ next => AlignedFrom (fresh || decide (0 < size)) next
  | _, fresh, .challenge _ _ _ next => fresh = true ∧ AlignedFrom false next

/-- Static challenge alignment forwarding to `Codec.ChallengesAligned`. -/
def ChallengesAligned {schedule : StaticProtocol} (sc : StaticCodec U schedule) : Prop :=
  sc.AlignedFrom true

private theorem alignedFrom_toCodec : ∀ {schedule : StaticProtocol} (sc : StaticCodec U schedule)
    (fresh : Bool), sc.AlignedFrom fresh → Codec.AlignedFrom schedule.toProtocol fresh
      (toCodec schedule sc)
  | _, .done, _, _ => trivial
  | _, .message _ _ _ _ _ next, _, h => fun _ => alignedFrom_toCodec next _ h
  | _, .challenge _ _ _ next, _, h => ⟨h.1, alignedFrom_toCodec next false h.2⟩

/-- Static alignment implies tree-general `Codec.ChallengesAligned`. -/
theorem toCodec_challengesAligned {schedule : StaticProtocol} {sc : StaticCodec U schedule}
    (h : sc.ChallengesAligned) : (toCodec schedule sc).ChallengesAligned :=
  alignedFrom_toCodec sc true h

private theorem opsToChallenge_eq : ∀ (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (node : ChallengeNode plainRoles schedule.toProtocol),
    opsToChallenge schedule sc node = Codec.opsToChallenge (toCodec schedule sc) node
  | .done, .done, node => node.val.elim
  | .message _ _, .message _ _ _ _ _ _, ⟨.inl (), h⟩ => nomatch h
  | .message _ tail, .message _ _ _ _ _ next, ⟨.inr ⟨move, node⟩, h⟩ => by
      change _ ++ opsToChallenge tail next ⟨node, h⟩ =
        _ ++ Codec.opsToChallenge (toCodec tail next) ⟨node, h⟩
      rw [opsToChallenge_eq tail next ⟨node, h⟩]
      rfl
  | .challenge _ _, .challenge _ _ _ _, ⟨.inl (), _⟩ => rfl
  | .challenge _ tail, .challenge _ _ _ next, ⟨.inr ⟨⟨⟩, node⟩, h⟩ => by
      change _ ++ opsToChallenge tail next ⟨node, h⟩ =
        _ ++ Codec.opsToChallenge (toCodec tail next) ⟨node, h⟩
      rw [opsToChallenge_eq tail next ⟨node, h⟩]
      rfl

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]

/-- Static wrapper forwarding to `Codec.honestSqueezeInput_eq_some_iff`. -/
theorem honestSqueezeInput_eq_some_iff {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (table : SpongeTable StmtIn U)
    (key : SqueezeKey StmtIn U δ schedule.toProtocol) (input : CanonicalSpongeState U) :
    honestSqueezeInput (toCodec schedule sc) table key = some input ↔
      key.block * SpongeSize.R U < (toCodec schedule sc).challengeSize key.node ∧
      ∃ capacity calls final, table.hashLookup key.stmt = some capacity ∧
        runSpongeOps table.partialPermutation (startSponge capacity)
          (opsToKey schedule sc key) = some (calls, final) ∧ final.state = input := by
  simpa only [opsToKey, Codec.opsToKey, opsToChallenge_eq] using
    Codec.honestSqueezeInput_eq_some_iff (toCodec schedule sc) table key input

/-- Static wrapper forwarding to `Codec.honestSqueezeInput_injective`. -/
theorem honestSqueezeInput_injective {δ : Nat} (schedule : StaticProtocol)
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    {table : SpongeTable StmtIn U} (hcf : table.CollisionFree)
    {key₁ key₂ : SqueezeKey StmtIn U δ schedule.toProtocol} {input : CanonicalSpongeState U}
    (h₁ : honestSqueezeInput (toCodec schedule sc) table key₁ = some input)
    (h₂ : honestSqueezeInput (toCodec schedule sc) table key₂ = some input) :
    key₁ = key₂ :=
  Codec.honestSqueezeInput_injective (toCodec schedule sc) (toCodec_challengesAligned haligned)
    hcf h₁ h₂

end Interactive.DuplexSponge.StaticCodec
