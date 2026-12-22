/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Runner
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.QueryBounds

/-!
# Shared permutation-query budgets for duplex-sponge Fiat–Shamir

The rate-block budget `Codec.HasHonestBudget` bounds the honest permutation calls of both the
prover (in zero knowledge) and the verifier (in soundness and knowledge soundness) along every
branch of a `ProtocolSpec` tree.

## Main definitions

* `rateBlocks`: the number of rate blocks covering `n` units, `⌈n / R⌉`.
* `Codec.HasHonestBudget`: every branch of a codec fits within the given permutation budget.
* `verifierQueryBound`: `1 + rateBlocks U δ + H` sponge queries for a salt of length `δ` and
  honest move budget `H`.

## Main results

* `completeSponge_isTotalQueryBound`: completing any protocol path makes at most `H` forward
  permutation calls under `Codec.HasHonestBudget`.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {U : Type} [SpongeUnit U] [SpongeSize U]

/-- The number of rate blocks covering `n` units, `⌈n / R⌉`. -/
def rateBlocks (U : Type) [SpongeSize U] (n : Nat) : Nat :=
  (n + SpongeSize.R U - 1) / SpongeSize.R U

/-- Every branch of the codec fits within the given honest permutation budget, before salt
absorption. Each occurrence spends the rate blocks of its encoded length. -/
def Codec.HasHonestBudget : (protocol : ProtocolSpec) → Codec protocol U → Nat → Prop
  | .pure _, _, _ => True
  | .liftBind (.message X) rest, codec, bound =>
      let length := codec.messageSize ⟨.inl (), rfl⟩
      let cost := rateBlocks U length
      cost ≤ bound ∧
        ∀ message : X, Codec.HasHonestBudget (rest message) (codec.child message) (bound - cost)
  | .liftBind (.challenge _) rest, codec, bound =>
      let length := codec.challengeSize ⟨.inl (), rfl⟩
      let cost := rateBlocks U length
      cost ≤ bound ∧ Codec.HasHonestBudget (rest ()) (codec.child ()) (bound - cost)

/-- Uniform bound on the sponge queries made by the DSFS verifier with salt length `δ` and
honest move budget `H`: one hash query, `⌈δ / R⌉` permutation calls to absorb the salt, and `H`
permutation calls for the protocol moves. -/
def verifierQueryBound (U : Type) [SpongeSize U] (δ H : Nat) : Nat :=
  1 + rateBlocks U δ + H

/-- Completing any protocol path makes at most `H` permutation calls whenever the codec satisfies
`Codec.HasHonestBudget protocol codec H`, regardless of the starting cursors. -/
theorem completeSponge_isTotalQueryBound : {protocol : ProtocolSpec} → (codec : Codec protocol U) →
    {H : Nat} → Codec.HasHonestBudget protocol codec H → (path : Path protocol) →
    (sponge : CanonicalDuplexSponge U) →
    IsTotalQueryBound (completeSponge protocol codec path sponge) H
  | .pure _, _, _, _, ⟨⟩, _ => trivial
  | .liftBind (.message X) rest, codec, H, hBudget, ⟨message, path⟩, sponge => by
    obtain ⟨hCost, hRest⟩ := hBudget
    let cost := rateBlocks U (codec.messageSize ⟨.inl (), rfl⟩)
    rw [completeSponge]
    refine (isTotalQueryBound_bind (n₁ := cost) (n₂ := H - cost) ?_ fun next => ?_).mono
      (by omega)
    · simpa only [cost, rateBlocks, Vector.length_toList] using
        _root_.DuplexSponge.absorb_isTotalQueryBound_blocks sponge
          (codec.encode ⟨.inl (), rfl⟩ message).toList
    · exact isTotalQueryBound_bind (n₂ := 0)
        (completeSponge_isTotalQueryBound (codec.child message) (hRest message) path next)
        fun _ => trivial
  | .liftBind (.challenge C) rest, codec, H, hBudget, ⟨⟨⟩, path⟩, sponge => by
    obtain ⟨hCost, hRest⟩ := hBudget
    let cost := rateBlocks U (codec.challengeSize ⟨.inl (), rfl⟩)
    rw [completeSponge]
    refine (isTotalQueryBound_bind (n₁ := cost) (n₂ := H - cost) ?_ fun ⟨_, next⟩ => ?_).mono
      (by omega)
    · exact _root_.DuplexSponge.squeeze_isTotalQueryBound_blocks sponge
        (codec.challengeSize ⟨.inl (), rfl⟩)
    · exact isTotalQueryBound_bind (n₂ := 0)
        (completeSponge_isTotalQueryBound (codec.child ()) hRest path next)
        fun _ => trivial

end Interactive.DuplexSponge
